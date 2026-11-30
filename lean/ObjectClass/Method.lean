import ObjectClass.Rewrite
import ObjectClass.Deferred

open Lean Elab Command Parser.Command

namespace ObjectClass

/-! メソッドと、その補助の定義 m._impl。 -/

/-- メソッドの補助の定義を作る。メソッドの引数より前に、使う引数とフィールド（method.dependencies）を取る。
    methods は先行するメソッドである。フィールドと let で束縛するメソッドには、ユーザーの書いた名前と
    衝突しない名前を付ける。let はメソッドの引数より外に置き、メソッドの引数に隠されないようにする。
    copy なら、先行するメソッドを補助の定義の適用ではなく、本体を書き写した let で読む。本体が先行するメソッドを
    名前で参照できるように（例えば unfold f）、メソッドの let には書いた名前を付け、型と本体で同じ let を共有する。 -/
def elaborateImplCore (outers : Array Outer) (methods : Array Method) (method : Method)
    (copy : Bool) : CommandElabM Unit := withFreshMacroScope do
  let mainModule ← getMainModule
  let scope ← getCurrMacroScope
  let hide := fun (x : Name) => Lean.addMacroScope mainModule x scope
  let methods := if copy then methods.map ({ · with hasImpl := false }) else methods
  let rename := fun (x : Name) =>
    if copy && methods.any (·.name.getId == x.getRoot) then x else hide x
  let expand (term : Term) : CommandElabM Term := do
    withOuters outers (← withMethods methods term `self rename (ownArgument hide)) hide
  let mut binders : Array (TSyntax ``Parser.Term.bracketedBinder) := #[]
  for member in method.dependencies do
    match member.kind with
    | .parameter =>
      binders := binders.push (← `(bracketedBinder| ($(mkIdent member.name) : $(member.type))))
    | .instance => binders := binders.push (← `(bracketedBinder| [$(member.type)]))
    | .field =>
      let type ← expand ⟨member.parts[0]!⟩
      binders := binders.push (← `(bracketedBinder| ($(mkIdent (hide member.name)) : $type)))
    | .method => pure ()
  let impl := mkIdentFrom method.name (`_root_ ++ method.impl)
  let omitted := method.resultType.raw.isOfKind ``Parser.Term.hole
  let implBinders := binders
  -- 証明を与えていない証明責務があれば、補助の定義もそれを引数に取りうる。
  let declare (type? : Option Term) (body : Term) : CommandElabM Unit := withRef method.name do
    let body ← `(no_implicit_lambda% $body)
    routeDeclaration false
      (elaborateThreaded method.impl method.name (implBinders.map (·.raw)) (type?.map (·.raw)) body false)
      (match type? with
        | some type => do
          elabCommand (← `(command| @[reducible] def $impl:ident $implBinders* : $type := $body))
        | none => do
          elabCommand (← `(command| @[reducible] def $impl:ident $implBinders* := $body)))
  if copy then
    let body ← if omitted then pure method.body else `(($(method.body) : $(method.resultType)))
    declare none (← expand (← funBinders method.binders body))
    return
  let body ← expand (← funBinders method.binders method.body)
  if omitted then
    declare none body
  else
    declare (some (← expand (← forallBinders method.binders method.resultType))) body

/-- 構文 stx が、先行するメソッド methods を self. なしの名前で参照するか。 -/
partial def refersByName (methods : Array Method) (stx : Syntax) : Bool :=
  (stx.isIdent && methods.any (·.name.getId == stx.getId)) || stx.getArgs.any (refersByName methods)

/-- 構文 stx の中の tactic のブロック。 -/
partial def tacticBlocks (stx : Syntax) : Array Syntax :=
  if stx.isOfKind ``Parser.Term.byTactic then #[stx] else stx.getArgs.flatMap tacticBlocks

/-- メッセージ message が、構文 stx の範囲にあるか。 -/
def isWithin (fileMap : FileMap) (stx : Syntax) (message : Message) : Bool := Id.run do
  let some start := stx.getPos? | return false
  let some stop := stx.getTailPos? | return false
  let pos := (fileMap.ofPosition message.pos).byteIdx
  return start.byteIdx ≤ pos && pos ≤ stop.byteIdx

/-- 補助の定義の中で先行するメソッドの本体を書き写すと、作れるようになることがあるか。
    そうなるのは、本体が先行するメソッドを self. なしの名前で参照するとき（例えば unfold f）と、
    tactic が失敗したとき（補助の定義の適用を展開できない omega など）である。messages は補助の定義のメッセージである。 -/
def mayNeedCopies (methods : Array Method) (stx : Syntax) (messages : MessageLog) :
    CommandElabM Bool := do
  if refersByName methods stx then return true
  let fileMap ← getFileMap
  return messages.toList.any fun message =>
    message.severity == .error && (tacticBlocks stx).any (isWithin fileMap · message)

/-- 構文 stx が、クラス className 自身か、単独の self を参照するか。
    そのメソッドは、まだないクラスを使うので、補助の定義の中では読めない。 -/
partial def refersToClass (className : Name) (stx : Syntax) : Bool :=
  (stx.isIdent && (stx.getId == `self || stx.getId == className ||
    stx.getId == className.componentsRev.head!)) ||
    stx.getArgs.any (refersToClass className)

/-- 構文 stx が、クラス className そのものを名前で参照するか。 -/
partial def namesClass (className : Name) (stx : Syntax) : Bool :=
  (stx.isIdent && (stx.getId == className || stx.getId == className.componentsRev.head!)) ||
    stx.getArgs.any (namesClass className)

/-- 構文 stx が、クラス className の static def のうち names のどれかを参照するか（f か C.f の形）。 -/
partial def refersToStatic (className : Name) (names : Array Name) (stx : Syntax) : Bool :=
  (stx.isIdent && names.any fun name =>
    name.isPrefixOf stx.getId || (className ++ name).isPrefixOf stx.getId ||
      (className.componentsRev.head! ++ name).isPrefixOf stx.getId) ||
    stx.getArgs.any (refersToStatic className names)

/-- メソッドの補助の定義を作り、作れたかと、本体のエラーを報告したかを返す。
    メソッドがクラス自身か単独の self を参照するなら、補助の定義を作らない。
    先行するメソッドを補助の定義の適用で読んで作れなければ、本体を書き写して読む（mayNeedCopies のときだけ）。
    どちらでも作れず、メソッドの構文の中にエラーがあれば、本体の誤りなので、前者のエラーから回復した宣言を残し、
    そのエラーを報告する。後続のメソッドとフィールドの型は、その宣言を使うので、本体を書き写さずに済む。
    メソッドの構文の外のエラー（依存するフィールドの型の誤りなど）は報告しない。
    エラーがメソッドの構文の外だけにあれば、補助の定義を作らず、本体を書き写す。
    補助の定義はホバーの情報を残さない。 -/
def elaborateImpl (outers : Array Outer) (className : Name) (methods : Array Method)
    (method : Method) : CommandElabM (Bool × Bool) := do
  let parts := mkNullNode (method.binders.map (·.raw) ++ #[method.resultType.raw, method.body.raw])
  if refersToClass className parts then return (false, false)
  let env ← getEnv
  let saved := (← get).messages
  let attempt (copy : Bool) : CommandElabM (Environment × MessageLog) := do
    setEnv env
    modify fun state => { state with messages := {} }
    try synchronously (withEnableInfoTree false (elaborateImplCore outers methods method copy))
    catch ex => logException ex
    return (← getEnv, (← get).messages)
  let keep (result : Environment) (messages : MessageLog) : CommandElabM Unit := do
    setEnv result
    modify fun state => { state with messages := messages.toList.foldl (·.add ·) saved }
  let (applied, appliedMessages) ← attempt false
  if !appliedMessages.hasErrors && applied.contains method.impl then
    keep applied appliedMessages
    return (true, false)
  if ← mayNeedCopies methods parts appliedMessages then
    let (copied, copiedMessages) ← attempt true
    if !copiedMessages.hasErrors && copied.contains method.impl then
      keep copied copiedMessages
      return (true, false)
  let fileMap ← getFileMap
  let own : MessageLog := appliedMessages.toList.foldl (fun log message =>
    if isWithin fileMap (mkNullNode #[method.name.raw, parts]) message then log.add message else log) {}
  if own.hasErrors then
    keep applied own
    return (applied.contains method.impl, true)
  setEnv env
  modify fun state => { state with messages := saved }
  return (false, false)

/-- メソッド method を宣言する declare を実行する。補助の定義が本体のエラーを報告したなら、メッセージを残さない。
    補助の定義があれば、本体の警告は補助の定義で報告済みなので、エラーだけを残す。 -/
def reportLikeImpl (method : Method) (declare : CommandElabM Unit) : CommandElabM Unit := do
  let saved := (← get).messages
  modify fun state => { state with messages := {} }
  synchronously declare
  let produced := (← get).messages
  let shown (message : Message) :=
    !method.reported && (!method.hasImpl || message.severity == .error)
  modify fun state => { state with messages := produced.toList.foldl (fun log message =>
    if shown message then log.add message else log) saved }

/-- クラス current のメソッド name を作り、その補助の定義を作る。current のメンバーは、このメソッドより前のものである。 -/
def addMethod (outers : Array Outer) (current : Outer) (structureName : Name) (name : Ident)
    (binders : Array (TSyntax ``Parser.Term.bracketedBinder)) (resultType body : Term)
    (isLemma : Bool := false) (lateStatics : Array Name := #[]) : CommandElabM Method := do
  let parts := mkNullNode (binders.map (·.raw) ++ #[resultType.raw, body.raw])
  let method : Method := {
    name, binders, resultType, body, isLemma
    impl := (← getCurrNamespace) ++ structureName ++ name.getId ++ `_impl
    dependencies := dependencies outers current parts, hasImpl := false, reported := false }
  -- 構造体の後でなければ決まらないメソッドは、補助の定義を作らない。次の三つである。
  -- 証明を後回しにするメソッド、クラスの値そのもの（self 単体かクラス自身）を使うメソッド、
  -- それらか、クラス自身を使う static def を使うメソッド。
  -- 法則を省いた実装 self.toX は、後続のメソッドがどれも instance として使いうるので、後続はすべてこれにあたる。
  if hasHole parts (ellipsis := true) || refersToClass current.name parts ||
      refersToStatic current.name lateStatics parts ||
      current.methods.any fun m => m.postponed && refersTo (`self ++ m.name.getId) parts then
    return { method with postponed := true }
  let (hasImpl, reported) ← elaborateImpl outers current.name current.methods method
  let obligations ← if hasImpl then constantObligationArity method.impl else pure 0
  return { method with hasImpl, reported, obligations }

/-- 証明責務をもつメンバー self.m への @self.m を self.m に直し、証明責務の引数を補わせる。
    structureConstant は self の型の構造体の名前である。 -/
def withoutExplicitDeferred (structureConstant : Name) (stx : Syntax) : CommandElabM Syntax := do
  let env ← getEnv
  return stx.rewriteBottomUp fun node =>
    if node.isOfKind ``Parser.Term.explicit && node[1].isIdent && (`self).isPrefixOf node[1].getId then
      match env.find? (structureConstant ++ node[1].getId.replacePrefix `self .anonymous) with
      | some info => if obligationArity env info.type > 0 then node[1] else node
      | none => node
    else node

end ObjectClass
