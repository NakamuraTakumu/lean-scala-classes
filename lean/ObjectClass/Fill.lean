import ObjectClass.Deferred
import ObjectClass.Syntax
import ObjectClass.Implements

open Lean Elab Command

namespace ObjectClass

/-! ### 証明の差し込み（fill）

`fill 名前 := 証明` は、証明を検査せず、構文のまま保存する。名前は、fill を書いた場所の名前空間で修飾する。
クラスの展開は、証明責務になる位置（メンバーの `deferred`、implements で省いた法則、構造体の値の `, ..`）で、
証明責務の名前と同じ名前の fill を探す。あれば、その構文をその位置に差し込み、証明責務を作らない。
差し込みは構文の上で、メンバーを読む前に行う。だから証明は、メソッドの本体と同じ書き方（`self.x`）で書く。

- 保存する構文の位置の情報は捨てる（ほかのファイルの位置だから）。差し込むときは、差し込む位置の情報に置き換える。
- 名前は、fill を書いた場所で大域の定数として解決しておく。局所変数は、差し込んだ位置のものが優先する。
  ただし、クラスのメンバーと同じ名前は、差し込むときに解決を捨て、クラスの中で読む（メンバーを指すように）。
- クラスの名前で始まる fill が、クラスの展開の後に使われずに残れば、エラーにする。 -/

/-- 保存した fill。キーは名前空間で修飾した名前。 -/
initialize fillExt : SimplePersistentEnvExtension (Name × Syntax) (NameMap Syntax) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun map (key, proof) => map.insert key proof
    addImportedFn := fun modules => modules.foldl (init := {}) fun map entries =>
      entries.foldl (fun map (key, proof) => map.insert key proof) map }

/-- このファイルの展開で使った fill のキー。 -/
initialize usedFillExt : EnvExtension NameSet ← registerEnvExtension (pure {})

/-- 展開しているクラス（内部クラスを含む）のメンバーの名前。fill の中のこれらの名前は、事前の解決を使わない。 -/
initialize memberNamesExt : EnvExtension NameSet ← registerEnvExtension (pure {})

/-- 名前の先頭が names にある識別子から、事前の解決を外す。 -/
partial def unshadow (names : NameSet) : Syntax → Syntax
  | .ident info raw val pre => .ident info raw val (if names.contains val.getRoot then [] else pre)
  | .node info kind args => .node info kind (args.map (unshadow names))
  | stx => stx

/-- 構文のすべての位置の情報を info にする。 -/
partial def relocate (info : SourceInfo) : Syntax → Syntax
  | .node _ kind args => .node info kind (args.map (relocate info))
  | .atom _ val => .atom info val
  | .ident _ _ val pre => .ident info (toString val).toRawSubstring val pre
  | .missing => .missing

/-- 名前を、今の scope で大域の定数として解決しておく（解決の候補を構文に持たせる）。 -/
partial def preresolve (stx : Syntax) : CommandElabM Syntax := do
  match stx with
  | .ident info raw val [] =>
    let candidates ← try resolveGlobalName val catch _ => pure []
    return .ident info raw val (candidates.map fun (name, fields) => .decl name fields)
  | .node info kind args => return .node info kind (← args.mapM preresolve)
  | _ => return stx

syntax (name := fillCommand) "fill " ident " := " term : command

/-- `fill 名前 := 証明`：証明を検査せず、構文のまま保存する。 -/
@[command_elab fillCommand] def elaborateFill : CommandElab := fun stx => do
  let key := (← getCurrNamespace) ++ stx[1].getId
  if (fillExt.getState (← getEnv)).contains key then
    throwErrorAt stx[1] m!"fill {key} は、すでにある"
  let proof ← preresolve stx[3]
  modifyEnv (fillExt.addEntry · (key, relocate .none proof))

/-- 差し込んだ証明。文字列は fill のキーで、エラーに添える。 -/
syntax (name := fillTerm) "fill_term% " str term : term

/-- 差し込んだ証明を、その位置の命題で検査する。エラーには fill のキーを添える。
    tactic のエラーもここで受け取れるよう、証明はこの中で読み切る。 -/
@[term_elab fillTerm] def elaborateFillTerm : Term.TermElab := fun stx expectedType? => do
  let key := stx[1].isStrLit?.getD ""
  let some expectedType := expectedType? | throwError m!"fill {key}: 期待される型が分からない"
  Term.tryPostponeIfMVar expectedType
  let mark := fun (data : MessageData) => m!"fill {key}: " ++ data
  let saved := (← getThe Core.State).messages
  modifyThe Core.State ({ · with messages := {} })
  let marked := fun (message : Message) =>
    if message.severity == .error then { message with data := mark message.data } else message
  let restore : Term.TermElabM Unit := do
    let produced := (← getThe Core.State).messages
    let messages := produced.toList.foldl (fun log message => log.add (marked message)) saved
    modifyThe Core.State fun state => { state with messages }
  let proof ← try
      withOptions (Elab.async.set · false) <| Term.withSynthesize do
        Term.elabTermEnsuringType stx[2] expectedType
    catch ex =>
      restore
      match ex with
      | .error ref data => throw (.error ref (mark data))
      | _ => throw ex
  restore
  return proof

/-- キーの接頭辞 prefixes のどれかで始まる（それ自身ではない）fill。 -/
def fillsUnder (prefixes : Array Name) : CommandElabM (Array (Name × Syntax)) := do
  return (fillExt.getState (← getEnv)).foldl (init := #[]) fun found key proof =>
    if prefixes.any (fun p => p.isPrefixOf key && p != key) then found.push (key, proof) else found

/-- fill key を、このファイルの展開で使ったものとする。 -/
def markFillUsed [Monad m] [MonadEnv m] (key : Name) : m Unit :=
  modifyEnv (usedFillExt.modifyState · (·.insert key))

/-- fill の証明 proof を、位置 ref に差し込む構文。 -/
def filledTerm (names : NameSet) (key : Name) (proof ref : Syntax) : Syntax :=
  relocate (SourceInfo.fromRef ref)
    (mkNode ``fillTerm #[mkAtom "fill_term%", Syntax.mkStrLit (toString key), unshadow names proof])

/-- 構文の中の deferred の名前（名前のあるものだけ）。構文の引用の中は見ない。 -/
partial def deferredNames (stx : Syntax) : Array Name :=
  if isQuotation stx then #[]
  else if stx.isOfKind ``deferredTerm then (stx[1].getOptional?.map (·.getId)).toArray
  else stx.getArgs.flatMap deferredNames

/-- numberAnonymousHoles の本体。状態は、これまでに名付けた穴の数。 -/
partial def numberHolesFrom (inTactic : Bool) (stx : Syntax) : StateT Nat CommandElabM Syntax := do
  if isQuotation stx then return stx
  match stx with
  | .node info kind args =>
    if kind == ``deferredTerm && args[1]!.getNumArgs == 0 then
      if inTactic then
        throwErrorAt stx "名前のない deferred が tactic の中にあるので、番号 h_i が出現順と合わないことがある。fill で埋めるには、deferred に名前を付ける"
      modify (· + 1)
      let name := Name.mkSimple s!"h_{← get}"
      return .node info kind #[args[0]!, mkNullNode #[mkIdentFrom args[0]! name]]
    let inTactic := inTactic || kind == ``Parser.Term.byTactic
    return .node info kind (← args.mapM (numberHolesFrom inTactic))
  | _ => return stx

/-- 名前のない deferred に、出現順に h_1, h_2, … と名付ける。展開は穴を作った順に番号を付けるが、
    作る順は、tactic の中の穴と、期待される型が決まらず後回しにした項の中の穴でだけ、出現順と食い違う。
    前者は構文から分かるのでエラーにする（後者は分からない。食い違えば、fill の命題が合わずエラーになる）。 -/
def numberAnonymousHoles (body : Syntax) : CommandElabM Syntax :=
  return (← (numberHolesFrom false body).run 0).1

/-- メンバーの本体 body の証明の穴に、fill を差し込む。prefixes は、そのメンバーの証明責務の名前の接頭辞の候補。
    - 名前のある deferred（名前を付けた穴、構造体のフィールドの穴、本体まるごとの proof）は、同じ名前の fill で埋める。
    - 残った fill は、`, ..` で省いた命題のフィールドとみなし、`..` をもつ構造体の値にフィールドとして足し、`..` を外す。
    fill がなければ、本体を変えない。名前のない穴（h_1, h_2, …）は埋めない。 -/
def spliceFills (prefixes : Array Name) (body : Syntax) : CommandElabM Syntax := do
  let fills ← fillsUnder prefixes
  if fills.isEmpty then return body
  let names := memberNamesExt.getState (← getEnv)
  let find := fun (name : Name) => prefixes.findSome? fun p => fills.find? (·.1 == p ++ name)
  let body := nameHoles none (nameWholeBody body)
  -- 名前のない穴（h_1, h_2, …）を埋める fill があれば、名前のない穴に出現順で h_i と名付ける
  let body ← if fills.any (fun (key, _) => prefixes.contains key.getPrefix &&
      (key.getString!.startsWith "h_")) then numberAnonymousHoles body else pure body
  let mut matched : Array Name := #[]
  for name in deferredNames body do
    if let some (key, _) := find name then matched := matched.push key
  let body := Id.run <| body.replaceM fun node => do
    if isQuotation node then return some node
    unless node.isOfKind ``deferredTerm do return none
    let some id := node[1].getOptional? | return none
    let some (key, proof) := find id.getId | return none
    return some (filledTerm names key proof node)
  matched.forM markFillUsed
  -- 残った fill は、`..` で省いたフィールドに使う
  let leftovers := fills.filter fun (key, _) =>
    !matched.contains key && prefixes.contains key.getPrefix
  if leftovers.isEmpty || !hasStructEllipsis body then return body
  -- 足したフィールドは、どれが構造体のフィールドかが型を読むまで分からないので、fill_ellipsis% に任せる。
  -- `..` は残す（データのフィールドの扱いは変えない）。
  let keys : Array (TSyntax `str) := leftovers.map fun (key, _) => ⟨Syntax.mkStrLit (toString key)⟩
  let body ← body.replaceM fun node => do
    if isQuotation node then return some node
    unless node.isOfKind ``Parser.Term.structInst && node[3][0].getNumArgs > 0 &&
        node[1].getNumArgs == 0 do return none
    let fields := node[2][0].getSepArgs
    let mut added : Array Syntax := #[]
    for (key, proof) in leftovers do
      let name := mkIdentFrom node[3] (Name.mkSimple key.getString!)
      added := added.push (← `(Parser.Term.structInstField| $name:ident :=
        $(⟨filledTerm names key proof node[3]⟩):term)).raw
    let struct : Term := ⟨node.setArg 2 (node[2].setArg 0 (withSeparators node (fields ++ added)))⟩
    return some (← `(fill_ellipsis% [$keys,*] $struct)).raw
  return body

/-- クラスのメンバー members の本体に fill を差し込む。内部クラスのメンバーにも差し込む。
    classPath はクラスの名前（名前空間で修飾したもの）。nested なら内部クラスで、構造体の名前は C.D.Class でもありうる。 -/
partial def spliceMembers (classPath : Name) (nested : Bool) (members : Array Syntax) :
    CommandElabM (Array Syntax) :=
  members.mapM fun member => do
    if member.isOfKind ``nestedClass || member.isOfKind ``nestedClassImplements then
      let membersIndex := if member.isOfKind ``nestedClassImplements then 6 else 4
      let inner ← spliceMembers (classPath ++ member[1].getId) true member[membersIndex].getArgs
      return member.setArg membersIndex (mkNullNode inner)
    let last := member.getNumArgs - 1
    if member[1].isToken "def" then
      let name := member[2].getId
      let prefixes := if nested then #[classPath ++ name, classPath ++ `Class ++ name]
        else #[classPath ++ name]
      return member.setArg last (← spliceFills prefixes member[last])
    else if member[1].isToken "static" then
      return member.setArg last (← spliceFills #[classPath ++ member[3].getId] member[last])
    else return member

/-- クラスの本体 members と implements の型 header に現れるメンバーの名前（内部クラスのものも含む）。 -/
partial def classMemberNames (header members : Array Syntax) : CommandElabM NameSet := do
  let mut names : NameSet := {}
  for type in header do
    if let some name ← writtenImplementationName? type then names := names.insert name
  for member in members do
    if member.isOfKind ``nestedClass || member.isOfKind ``nestedClassImplements then
      let hasHeader := member.isOfKind ``nestedClassImplements
      names := names.insert member[1].getId
      let nestedHeader := if hasHeader then member[4].getArgs.filter (!·.isAtom) else #[]
      for name in ← classMemberNames nestedHeader member[if hasHeader then 6 else 4].getArgs do
        names := names.insert name
    else if member[1].isToken "static" then names := names.insert member[3].getId
    else if member[2].isIdent then names := names.insert member[2].getId
  return names

/-- implements で省いた法則 fieldName の fill。valueConstant は値 toX の定数の名前。あれば使ったものとする。 -/
def implementationFill (valueConstant fieldName : Name) (ref : Syntax) :
    CommandElabM (Option Syntax) := do
  let key := valueConstant ++ fieldName
  let some proof := (fillExt.getState (← getEnv)).find? key | return none
  markFillUsed key
  return some (filledTerm (memberNamesExt.getState (← getEnv)) key proof ref)

/-- クラス classPath の名前で始まる fill のうち、使われなかったものをエラーにする。 -/
def checkUnusedFills (classPath : Name) (ref : Syntax) : CommandElabM Unit := do
  let used := usedFillExt.getState (← getEnv)
  for (key, _) in ← fillsUnder #[classPath] do
    unless used.contains key do
      logErrorAt ref m!"fill {key} は、クラス {classPath} のどの証明の穴にも使われなかった（名前の綴りと、証明を後回しにした位置を確かめる）"

end ObjectClass
