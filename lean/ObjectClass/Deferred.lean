import Lean

open Lean Elab Command Parser.Command

namespace ObjectClass

/-! ### 証明の後回し（deferred）

証明の位置に `deferred` と書くと、展開時にその位置の命題 S を推論し、証明責務にする。

- 証明責務 n は、命題だけの型クラス `n.Obligation` で表す。フィールドは S の証明一つである。
- 証明責務を使う宣言は、instance の引数 `[n.Obligation]` を先頭に取る。
  証明責務をもつ宣言を後の宣言が使うと、Lean の instance の解決が、同じ引数を後の宣言にも足す。
- 証明は別のファイル（-p）で `provide n := 証明` と与える。これは定理 n と、`n.Obligation` の instance を宣言する。
  その後は、証明責務をもつ宣言を、ふつうの宣言として使える。

展開の間、穴は、型に印（mdata）を付けたメタ変数で表す。穴を書ける場所かどうかは、オプションで伝える。
どちらも展開の状態と一緒に巻き戻るので、展開のやり直しや並行する展開で食い違わない。 -/

section Deferred
open Meta Term

/-- 宣言した証明責務。names は宣言の順に並ぶ。 -/
structure Obligations where
  names : Array Name := #[]
  set : NameSet := {}

instance : Inhabited Obligations := ⟨{}⟩

def Obligations.add (obligations : Obligations) (name : Name) : Obligations :=
  { names := obligations.names.push name, set := obligations.set.insert name }

initialize obligationExt : SimplePersistentEnvExtension Name Obligations ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Obligations.add
    addImportedFn := fun modules =>
      modules.foldl (init := {}) fun obligations entries => entries.foldl Obligations.add obligations }

/-- 証明責務 obligation を表す型クラスの名前。 -/
def obligationClass (obligation : Name) : Name := obligation ++ `Obligation

/-- 型クラスの instance から、証明責務の命題の証明を取り出す定理の名前。 -/
def obligationProof (obligation : Name) : Name := obligationClass obligation ++ `out

/-- `provide` が登録する instance の名前。 -/
def obligationInstance (obligation : Name) : Name := obligationClass obligation ++ `provided

/-- 型クラスの名前 className が証明責務を表すなら、その証明責務の名前。 -/
def obligationOfClass? (env : Environment) : Name → Option Name
  | .str obligation "Obligation" =>
    if (obligationExt.getState env).set.contains obligation then some obligation else none
  | _ => none

/-- 型 type の先頭に並ぶ、証明責務の引数の数。 -/
def obligationArity (env : Environment) (type : Expr) : Nat := Id.run do
  let mut type := type
  let mut count := 0
  repeat
    match type with
    | .forallE _ domain body .instImplicit =>
      if (domain.getAppFn.constName?.bind (obligationOfClass? env)).isSome then
        count := count + 1
        type := body
      else break
    | _ => break
  return count

/-- 宣言 constant の先頭に並ぶ、証明責務の引数の数。 -/
def constantObligationArity [Monad m] [MonadEnv m] (constant : Name) : m Nat := do
  let env ← getEnv
  return match env.find? constant with
    | some info => obligationArity env info.type
    | none => 0

/-- まだ証明を与えていない証明責務。宣言の順に並ぶ。 -/
def pendingObligations [Monad m] [MonadEnv m] : m (Array Name) := do
  let env ← getEnv
  return (obligationExt.getState env).names.filter fun obligation =>
    !env.contains (obligationInstance obligation)

/-- 証明の後回し。名前は deferred と同じ行に続けて書く。行の一致は deferred 自身の位置と比べる
    （外側の構文が保存した位置と比べると、クラスの最初のメンバーの行でしか名前を読めない）。 -/
syntax (name := deferredTerm) withPosition("deferred" (ppSpace lineEq ident)?) : term

/-- 穴のメタ変数の型に付ける印。値は穴の名前（名前がなければ anonymous）である。 -/
def holeKey : Name := `objectclass.hole

/-- 穴を作った順。名前のない穴に、作った順に番号を付けるために使う。 -/
def orderKey : Name := `objectclass.order

/-- 穴を書ける場所（証明責務を引数にする展開の中）で true にするオプション。 -/
def holesOption : Name := `objectclass.holes

@[term_elab deferredTerm] def elaborateDeferred : TermElab := fun stx expectedType? => do
  unless (← getOptions).getBool holesOption do
    throwError ("deferred は、クラスのメンバー（def, lemma, static def, static lemma）か、" ++
      "トップレベルの theorem と def の中でだけ書ける。フィールドの型では使えない")
  let some type := expectedType? | throwError "deferred: 期待される型が分からない"
  tryPostponeIfMVar type
  let type ← instantiateMVars type
  if type.isMVar then throwError "deferred: 期待される型が分からない"
  unless ← isProp type do
    throwError m!"deferred は証明の位置にだけ書ける。期待される型：{type}"
  let name := match stx[1].getOptional? with
    | some id => id.getId
    | none => .anonymous
  let data := (KVMap.empty.insert holeKey (.ofName name)).insert orderKey
    (.ofNat (← getMCtx).mvarCounter)
  let hole ← mkFreshExprMVar (mkMData data type)
  -- 後で与える証明は、穴の位置の局所変数を使いうるので、使ったものとして扱う
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      addTermInfo' stx decl.toExpr
  return hole

/-- 型 type が穴の型（引数を外に出した後の形 ∀ xs, 印 S も含む）なら、穴の名前と作った順。 -/
partial def holeData? : Expr → Option (Name × Nat)
  | .forallE _ _ body _ | .letE _ _ _ body _ => holeData? body
  | .mdata data body =>
    if data.contains holeKey then some (data.getName holeKey, data.getNat orderKey)
    else holeData? body
  | _ => none

/-- 式から穴の印を除く。 -/
partial def stripHoleData (e : Expr) : Expr :=
  e.replace fun
    | .mdata data body => if data.contains holeKey then some (stripHoleData body) else none
    | _ => none

/-- 構文が、構文の引用（`` `(…) ``）か。引用の中の deferred は、穴ではなく、穴を作る構文である。 -/
def isQuotation (stx : Syntax) : Bool :=
  match stx.getKind with
  | .str _ last => last == "quot" || last == "dynamicQuot" || last == "quotSeq"
  | _ => false

/-- fill を足した、末尾に `..` をもつ構造体の値。文字列は、足した fill のキーである。
    省いた命題のフィールドは fill で埋まるので、穴に数えない。 -/
syntax (name := fillEllipsis) "fill_ellipsis% " "[" str,* "]" term : term

/-- 構文が、末尾に `..` をもつ構造体の値を含むか。`match` の場合分けのパターンと、構文の引用の中は見ない。 -/
partial def hasStructEllipsis (stx : Syntax) : Bool :=
  if isQuotation stx || stx.isOfKind ``fillEllipsis then false
  else if stx.isOfKind ``Lean.Parser.Term.structInst && stx[3][0].getNumArgs > 0 &&
      stx[1].getNumArgs == 0 then
    true
  else if stx.isOfKind ``Lean.Parser.Term.matchAlt then
    hasStructEllipsis stx[stx.getNumArgs - 1]
  else
    stx.getArgs.any hasStructEllipsis

/-- 構造体の値のフィールドの並びを、区切り「,」を挟んだ構文の並びにする。 -/
def withSeparators (ref : Syntax) (fields : Array Syntax) : Syntax :=
  mkNullNode <| fields.foldl (init := #[]) fun acc entry =>
    if acc.isEmpty then #[entry] else acc.push (mkAtomFrom ref ",") |>.push entry

/-- 構文が `deferred` を含むか。構文の引用の中は見ない。 -/
partial def hasDeferred (stx : Syntax) : Bool :=
  if isQuotation stx then false
  else stx.isOfKind ``deferredTerm || stx.getArgs.any hasDeferred

/-- 構文が証明の穴を含むか。ellipsis なら、末尾に `..` をもつ構造体の値も穴に数える
    （クラスのメンバーで、省略した命題のフィールドを証明責務にするため）。 -/
def hasHole (stx : Syntax) (ellipsis := false) : Bool :=
  hasDeferred stx || (ellipsis && hasStructEllipsis stx)

/-- 名前のない `deferred` に、それを囲む最も内側の構造体のフィールドか名前付き引数の名前を付ける。 -/
partial def nameHoles (current : Option Name) (stx : Syntax) : Syntax :=
  match stx with
  | .node info kind arguments =>
    if kind == ``deferredTerm then
      match current, arguments[1]!.getNumArgs with
      | some name, 0 => .node info kind #[arguments[0]!, mkNullNode #[mkIdentFrom arguments[0]! name]]
      | _, _ => stx
    else
      let current :=
        if kind == ``Lean.Parser.Term.structInstField || kind == ``Lean.Parser.Term.namedArgument then
          match stx.find? (·.isIdent) with
          | some id => some id.getId
          | none => current
        else current
      .node info kind (arguments.map (nameHoles current))
  | _ => stx

/-- 本体が `let`、`letI`、`have` の連なりの後で名前のない `deferred` になるなら、その穴に proof と名付ける。
    型クラスを実装した後のメンバーの本体には `letI` が付くので、それを越えて見る。 -/
partial def nameWholeBody (body : Syntax) : Syntax :=
  if body.isOfKind ``deferredTerm && body[1].getNumArgs == 0 then nameHoles (some `proof) body
  else if [``Lean.Parser.Term.let, ``Lean.Parser.Term.letI, ``Lean.Parser.Term.have,
      ``Lean.Parser.Term.haveI].any body.isOfKind then
    body.setArg (body.getNumArgs - 1) (nameWholeBody body[body.getNumArgs - 1])
  else body

/-- 式の中で、構造体の値の `..` で残ったフィールドのメタ変数を、そのフィールドの名前に結びつける。 -/
partial def collectOmittedFields (e : Expr) : StateT (Std.HashMap MVarId Name) MetaM Unit := do
  match e with
  | .app .. =>
    let arguments := e.getAppArgs
    if let .const c _ := e.getAppFn then
      if let some (.ctorInfo ctor) := (← getEnv).find? c then
        if let some info := getStructureInfo? (← getEnv) ctor.induct then
          for i in [ctor.numParams:arguments.size] do
            if let .mvar m := (← instantiateMVars arguments[i]!).getAppFn then
              if let some fieldName := info.fieldNames[i - ctor.numParams]? then
                unless (← get).contains m do modify (·.insert m fieldName)
    for a in arguments do collectOmittedFields a
  | .lam _ t b _ | .forallE _ t b _ => collectOmittedFields t; collectOmittedFields b
  | .letE _ t v b _ => collectOmittedFields t; collectOmittedFields v; collectOmittedFields b
  | .mdata _ b => collectOmittedFields b
  | .proj _ _ b => collectOmittedFields b
  | _ => pure ()

/-- 局所変数 candidates のうち、式 terms に現れるものと、その型に現れるものを、candidates の順に返す。 -/
def usedOf (candidates : Array Expr) (terms : Array Expr) : MetaM (Array Expr) := do
  let mut state : CollectFVars.State := terms.foldl (fun state term => collectFVars state term) {}
  let mut used := #[]
  for candidate in candidates.reverse do
    if state.fvarSet.contains candidate.fvarId! then
      used := used.push candidate
      state := collectFVars state (← instantiateMVars (← inferType candidate))
  return used.reverse

/-- 宇宙変数 used を、宣言の宇宙変数の順に並べる。 -/
def sortLevelParams (used : Array Name) : TermElabM (List Name) := do
  let names ← getLevelNames
  match sortDeclLevelParams names names used with
  | .ok levelParams => return levelParams
  | .error message => throwError message

/-- まだ証明を与えていない証明責務 pending を、局所 instance にして k を呼ぶ。
    宇宙多相の証明責務は、宇宙をメタ変数にした局所 instance を二つ置く。一つの宣言の中で、二通りの宇宙で使える。 -/
partial def withObligations {α} (pending : List Name) (k : Array Expr → TermElabM α)
    (laws : Array Expr := #[]) : TermElabM α := do
  match pending with
  | [] => k laws
  | obligation :: rest =>
    let cls := obligationClass obligation
    let info ← getConstInfo cls
    let copies := if info.levelParams.isEmpty then 1 else 2
    let rec loop (i : Nat) (laws : Array Expr) : TermElabM α := do
      if i == copies then withObligations rest k laws
      else
        let levels ← mkFreshLevelMVars info.levelParams.length
        withLocalDecl (← Core.mkFreshUserName `inst) .instImplicit (Lean.mkConst cls levels) fun inst =>
          loop (i + 1) (laws.push inst)
    loop 0 laws

/-- 証明責務 obligation を、命題 statement の証明一つをフィールドにもつ型クラスとして宣言する。 -/
def declareObligation (obligation : Name) (levelParams : List Name) (statement : Expr) :
    MetaM Unit := do
  let cls := obligationClass obligation
  let self := Lean.mkConst cls (levelParams.map mkLevelParam)
  addDecl (.inductDecl levelParams 0
    [{ name := cls, type := mkSort .zero,
       ctors := [{ name := cls ++ `intro, type := mkForall `out .default statement self }] }] false)
  match addClass (← getEnv) cls with
  | .ok env => setEnv env
  | .error message => throwError message
  addDecl (.thmDecl {
    name := obligationProof obligation, levelParams
    type := mkForall `self .instImplicit self statement
    value := mkLambda `self .instImplicit self (mkProj cls 0 (mkBVar 0)) })
  modifyEnv (obligationExt.addEntry · obligation)

/-- 展開の後に残った証明の穴。 -/
structure Hole where
  mvar : MVarId
  /-- 穴の名前。名前がなければ anonymous。 -/
  name : Name
  /-- 作った順。 -/
  order : Nat

/-- 穴を順に証明責務にして、すべて割り当ててから k を呼ぶ。laws は、使える証明責務の局所 instance である。
    穴の命題 S が、section の変数 vars や先の証明責務に依存するときは、それらを S の前提に出す。 -/
partial def bindHoles {α} (declName : Name) (vars : Array Expr) (todo : List Hole)
    (laws : Array Expr) (seen : Array (Name × Expr × Expr)) (k : Array Expr → TermElabM α) :
    TermElabM α := do
  if todo.isEmpty then return ← k laws
  -- 命題が、まだ証明責務にしていない穴を含まないものから選ぶ
  let mut pick : Option Hole := none
  for hole in todo do
    let type ← instantiateMVars (← hole.mvar.getType)
    if ((← getMVars type).filter fun m => todo.any (·.mvar == m)).isEmpty then
      pick := some hole
      break
  let some hole := pick | throwError "証明責務の命題が互いに依存している"
  let rest := todo.filter (·.mvar != hole.mvar)
  let type ← levelMVarToParam (stripHoleData (← instantiateMVars (← hole.mvar.getType)))
  if type.hasMVar then throwError m!"証明責務の命題に決まらない部分が残った：{type}"
  let dependencies ← usedOf (laws ++ vars) #[type]
  let statement ← instantiateMVars (← mkForallFVars dependencies type)
  let name := declName ++ hole.name
  -- 字面が同じ命題の証明責務はまとめる（定義を展開しての比較はしない）
  if let some (_, _, proof) := seen.find? (·.2.1 == statement) then
    hole.mvar.assign (mkAppN proof dependencies)
    return ← bindHoles declName vars rest laws seen k
  if seen.any (·.1 == name) then
    throwError m!"同じ名前の証明責務が二つある：{name}"
  let levelParams ← sortLevelParams (collectLevelParams {} statement).params
  declareObligation name levelParams statement
  let levels := levelParams.map mkLevelParam
  withLocalDecl (← Core.mkFreshUserName `inst) .instImplicit
      (Lean.mkConst (obligationClass name) levels) fun inst => do
    let proof := mkApp (Lean.mkConst (obligationProof name) levels) inst
    hole.mvar.assign (mkAppN proof dependencies)
    bindHoles declName vars rest (laws.push inst) (seen.push (name, statement, proof)) k

/-- 宣言 declName を、使う証明責務を instance の引数にして宣言する。
    本体の証明の穴は、新しい証明責務にする。まだ証明を与えていない証明責務は、局所 instance として使える。
    typeSyntax? がなければ、型は本体から推論する。再帰と、`where` の補助の定義には対応しない。 -/
def elaborateThreaded (declName : Name) (ref : Syntax) (binders : Array Syntax)
    (typeSyntax? : Option Syntax) (body : Syntax) (isTheorem : Bool) (reducible : Bool := true) :
    CommandElabM Unit := do
  -- 本体がまるごと名前のない deferred なら、証明責務の名前は proof にする
  let body := nameHoles none (nameWholeBody body)
  let noncomputableScope := (← getScope).isNoncomputable
  let pending ← pendingObligations
  runTermElabM fun vars => withDeclName declName do
    withObligations pending.toList fun laws =>
    withOptions (·.setBool holesOption true) do
      -- Lean の def と同じく、引数と型では宇宙変数と暗黙の引数の自動束縛を許す。
      -- 本体では許さない（本体の未知の名前を引数にしないため）。本体を同じ引数の下で読むので、
      -- 引数を使ったことが未使用変数の検査に伝わる。
      let (type, value) ← withAutoBoundImplicit <|
        elabBinders binders fun xs => do
          let type ← match typeSyntax? with
            | some typeSyntax => elabType typeSyntax
            | none => mkFreshTypeMVar
          synthesizeSyntheticMVarsNoPostponing
          let xs ← addAutoBoundImplicits xs none
          withoutAutoBoundImplicit do
            let value ← elabTermEnsuringType body type
            synthesizeSyntheticMVarsNoPostponing
            return (← instantiateMVars (← mkForallFVars xs type),
              ← instantiateMVars (← mkLambdaFVars xs value))
      let type ← levelMVarToParam type
      let value ← levelMVarToParam (← instantiateMVars value)
      -- 残ったメタ変数は、穴か、構造体の値の `..` で残ったフィールドでなければならない
      let ((), omitted) ← (do collectOmittedFields value; collectOmittedFields type).run {}
      let mut holes : Array Hole := #[]
      for m in ((← getMVars value) ++ (← getMVars type)).toList.eraseDups do
        let holeType ← instantiateMVars (← m.getType)
        if let some (name, order) := holeData? holeType then
          holes := holes.push { mvar := m, name, order }
        else if let some fieldName := omitted[m]? then
          -- `..` で残ったフィールドは、フィールドの名前の証明責務にする
          unless ← isProp holeType do
            throwError m!"`..` で省略したフィールド {fieldName} が決まらない（省略できるのは命題のフィールドだけ）"
          holes := holes.push { mvar := m, name := fieldName, order := 0 }
        else
          throwError m!"決まらない部分が残った：{mkMVar m} : {holeType}"
      -- 名前のない穴に、作った順に h_1, h_2, … と名付ける
      let anonymous := (holes.filter (·.name.isAnonymous)).qsort (·.order < ·.order)
      holes := holes.map fun hole =>
        match anonymous.findIdx? (·.mvar == hole.mvar) with
        | some i => { hole with name := .mkSimple s!"h_{i + 1}" }
        | none => hole
      bindHoles declName vars holes.toList laws #[] fun laws => do
        let type := stripHoleData (← instantiateMVars type)
        let value := stripHoleData (← instantiateMVars value)
        -- 証明責務、section の変数の順に、使ったものだけを引数にする
        let used ← usedOf (laws ++ vars) #[type, value]
        let type ← levelMVarToParam (← instantiateMVars (← mkForallFVars used type))
        let value ← levelMVarToParam (← instantiateMVars (← mkLambdaFVars used value))
        if value.hasMVar || type.hasMVar then throwError "証明責務を割り当てたあとに決まらない部分が残った"
        let levelParams ← sortLevelParams
          (collectLevelParams (collectLevelParams {} type) value).params
        if isTheorem then
          addDecl (.thmDecl { name := declName, levelParams, type, value })
        else
          let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) value + 1)
          let decl := Declaration.defnDecl
            { name := declName, levelParams := levelParams, type := type, value := value,
              hints := hints, safety := .safe }
          addDecl decl
          if noncomputableScope then
            modifyEnv (addNoncomputable · declName)
          else
            compileDecl decl
          if reducible then
            setReducibleAttribute declName
        addDeclarationRangesFromSyntax declName ref ref

/-- 証明責務の名前 id を、現在の名前空間とその親で修飾して探す。 -/
def findObligation (id : Name) : CoreM Name := do
  let obligations := (obligationExt.getState (← getEnv)).set
  let mut current ← getCurrNamespace
  repeat
    if obligations.contains (current ++ id) then return current ++ id
    if current.isAnonymous then break
    current := current.getPrefix
  throwError m!"証明責務 {id} は見つからない"

syntax (name := provideCommand) "provide " ident " := " term : command

/-- `provide 証明責務 := 証明`：証明責務の命題を型にもつ定理を、証明責務の名前で宣言し、
    証明責務の型クラスの instance を登録する。
    命題が先の証明責務に依存するときは、先に provide した証明を代入する。 -/
@[command_elab provideCommand] def elaborateProvide : CommandElab := fun stx => do
  let obligation ← liftCoreM (findObligation stx[1].getId)
  liftTermElabM <| withDeclName obligation do
    let cls := obligationClass obligation
    let info ← getConstInfo cls
    let levels := info.levelParams.map mkLevelParam
    let constructor ← getConstInfo (cls ++ `intro)
    let env ← getEnv
    withLevelNames info.levelParams do
      let mut statement := constructor.type.bindingDomain!
      let mut prerequisites : Array Expr := #[]
      repeat
        let .forallE _ domain body .instImplicit := statement | break
        let some prerequisite := domain.getAppFn.constName?.bind (obligationOfClass? env) | break
        unless env.contains (obligationInstance prerequisite) do
          throwError m!"証明責務 {obligation} の命題は {prerequisite} を使うので、先に provide {prerequisite} を書く"
        prerequisites := prerequisites.push domain
        statement := body.instantiate1
          (Lean.mkConst (obligationInstance prerequisite) domain.getAppFn.constLevels!)
      let proof ← elabTermEnsuringType stx[3] statement
      synthesizeSyntheticMVarsNoPostponing
      let proof ← instantiateMVars proof
      if proof.hasMVar then throwError "証明に決まらない部分が残った"
      addDecl (.thmDecl
        { name := obligation, levelParams := info.levelParams, type := statement, value := proof })
      addDeclarationRangesFromSyntax obligation stx stx[1]
      -- 前提の instance は、どれも同じ命題の証明なので、provide した証明と定義上等しい
      let value := prerequisites.foldr (init := Lean.mkConst obligation levels) fun domain value =>
        mkLambda `inst .instImplicit domain value
      addDecl (.thmDecl {
        name := obligationInstance obligation, levelParams := info.levelParams
        type := Lean.mkConst cls levels
        value := mkApp (Lean.mkConst (cls ++ `intro) levels) value })
      addInstance (obligationInstance obligation) .global 1000

syntax (name := providedTerm) "provided " ident : term

/-- `provided 宣言名`：宣言の証明責務を、provide した証明で埋めた値。
    provide の後は、宣言名だけを書いても同じ値になる。証明責務が残っていれば、その名前を報告する。 -/
@[term_elab providedTerm] def elaborateProvided : TermElab := fun stx _ => do
  let decl ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let env ← getEnv
  let mut value ← mkConstWithFreshMVarLevels decl
  let mut type ← inferType value
  repeat
    let .forallE _ domain body .instImplicit := type | break
    let some obligation := domain.getAppFn.constName?.bind (obligationOfClass? env) | break
    unless env.contains (obligationInstance obligation) do
      throwError m!"証明責務 {obligation} がまだ与えられていない（provide {obligation} := … と書く）"
    let inst := Lean.mkConst (obligationInstance obligation) domain.getAppFn.constLevels!
    value := mkApp value inst
    type := body.instantiate1 inst
  return value

end Deferred

/-- 宣言を同期して elaborate する。宣言のメッセージを、すべてこのコマンドのメッセージとして受け取る。 -/
def synchronously (x : CommandElabM α) : CommandElabM α :=
  withScope (fun scope => { scope with opts := Elab.async.set scope.opts false }) x

/-- x を試す。エラーなく終われば、x の結果を残して none を返す。
    エラーがあれば、x の前の状態に戻して、x のメッセージを返す。 -/
def attemptLog (x : CommandElabM Unit) : CommandElabM (Option MessageLog) := do
  let saved ← get
  modify fun state => { state with messages := {} }
  let succeeded ← try
      synchronously x
      pure !(← get).messages.hasErrors
    catch exception =>
      if exception.isInterrupt then throw exception
      pure false
  if succeeded then
    modify fun state =>
      { state with messages := state.messages.toList.foldl (·.add ·) saved.messages }
    return none
  else
    let produced := (← get).messages
    set saved
    return some produced

/-- x を試す。エラーなく終われば true を返す。エラーがあれば、x の前の状態に戻して false を返す。 -/
def attempt (x : CommandElabM Unit) : CommandElabM Bool :=
  return (← attemptLog x).isNone

/-- メッセージ log のエラーが、instance が見つからないことを言うか。 -/
def lacksInstance (log : MessageLog) : CommandElabM Bool := do
  for message in log.toList do
    if message.severity == .error &&
        ((← message.data.toString).splitOn "failed to synthesize").length > 1 then
      return true
  return false

/-- 証明を与えていない証明責務があるときに、宣言を一つ作る。
    preferred は証明責務を使える状態で読む展開、native は Lean の通常の展開である。
    preferred を先に試す。native を先に試すと、証明責務をもつ instance が解決の候補から外れ、
    宣言が別の instance で読まれうる（例えば、ℕ の上に定めた圏の代わりに、ℕ の順序の圏が選ばれる）。
    preferred で作れなければ、native を試す。どちらでも作れなければ、エラーを報告する。
    - preferred が、通常の展開に証明責務の変数を足しただけのもの（limited でない）なら、
      preferred のエラーを報告する。
    - preferred が、証明責務を引数にする展開（limited。再帰などに対応しない）なら、native のエラーを
      report で報告する。ただし、native のエラーが instance の不足を言うなら、それは証明責務をもつ
      instance が候補から外れたためでありうるので、preferred のエラーを報告する。 -/
def preferWithObligations (preferred native : CommandElabM Unit)
    (report : CommandElabM Unit := native) (limited : Bool := false) : CommandElabM Unit := do
  unless ← attempt preferred do
    if let some log ← attemptLog native then
      if !limited || (← lacksInstance log) then preferred else report

/-- 検査用。クラスのメンバーを、証明を与えていない証明責務がなくても、証明責務を引数にする展開で読む。
    その展開が通常の展開と同じ宣言を作ることを、テストで確かめるために使う。 -/
register_option objectclass.forceThreaded : Bool := {
  defValue := false
  descr := "クラスのメンバーを、いつも証明責務を引数にする展開で読む（検査用）"
}

/-- クラスが生成する宣言を elaborate する。threaded は証明責務を引数にする展開、native は Lean の通常の展開である。
    証明の穴があれば threaded を使う。穴がなく、証明を与えていない証明責務もなければ native を使う。
    穴はないが、証明を与えていない証明責務があれば、宣言がそれを使いうるので、threaded を先に試す。 -/
def routeDeclaration (hasHole : Bool) (threaded native : CommandElabM Unit) : CommandElabM Unit := do
  if hasHole then threaded
  else if (← pendingObligations).isEmpty && !objectclass.forceThreaded.get (← getOptions) then native
  else preferWithObligations threaded native (limited := true)

/-- 証明責務 obligations を section の変数にして、x を実行する。
    Lean は、theorem 以外の宣言では、宣言が使った変数だけを宣言の引数にする。
    theorem では、変数にした証明責務をすべて引数にする（instance の変数は、依存する変数がなければ含まれる）。
    宇宙多相の証明責務は、その証明責務を宣言したときの宇宙変数の名前で置く。 -/
def withObligationVariables (obligations : Array Name) (x : CommandElabM α) : CommandElabM α := do
  let env ← getEnv
  let mut binders : Array (TSyntax ``Parser.Term.bracketedBinder) := #[]
  let mut levelNames : List Name := []
  for obligation in obligations do
    let cls := obligationClass obligation
    let some info := env.find? cls | continue
    let levels := info.levelParams.toArray.map fun name => mkIdent name
    for name in info.levelParams do
      unless levelNames.contains name do levelNames := name :: levelNames
    let cls := mkIdent (`_root_ ++ cls)
    if levels.isEmpty then
      binders := binders.push (← `(bracketedBinder| [$cls:ident]))
    else
      binders := binders.push (← `(bracketedBinder| [$cls:ident.{$levels,*}]))
  withScope (fun scope => { scope with
      levelNames := levelNames.filter (!scope.levelNames.contains ·) ++ scope.levelNames }) do
    unless binders.isEmpty do
      elabCommand (← `(command| variable $binders*))
    x

/-- まだ証明を与えていない証明責務を section の変数にして、x を実行する。 -/
def withPendingVariables (x : CommandElabM α) : CommandElabM α := do
  withObligationVariables (← pendingObligations) x

/-- 定数 info の引数のうち、証明責務の instance で、型、ほかの引数の型、本体のどれかが使うもの。 -/
def usedObligationArguments (info : ConstantInfo) : MetaM (Array Name) := do
  let env ← getEnv
  Meta.forallTelescope info.type fun xs resultType => do
    let mut places := #[resultType]
    if let some value := info.value? (allowOpaque := true) then places := places.push (value.beta xs)
    for x in xs do places := places.push (← Meta.inferType x)
    let mut used := #[]
    for x in xs do
      let some cls := (← Meta.inferType x).getAppFn.constName? | continue
      let some obligation := obligationOfClass? env cls | continue
      if places.any (·.containsFVar x.fvarId!) then used := used.push obligation
    return used

/-- 宣言の展開 declare を、証明責務を引き継がせて実行する。
    一度目は、証明を与えていない証明責務をすべて section の変数にして読み、できた定数が使った証明責務を
    調べて、結果を捨てる。二度目は、使った証明責務だけを変数にして読む（使わなければ、通常の展開で読む）。
    一度目が読めなければ、通常の展開を試す。それも読めなければ、証明責務を使える状態でのエラーを報告する
    （通常の展開のエラーは、証明責務をもつ instance の不足が混ざり、本当の誤りを隠す）。
    theorem と mutual に使う。theorem は変数にした証明責務をすべて引数にするので、使うものを先に調べる。 -/
def elaborateInheriting (declare : CommandElabM Unit) : CommandElabM Unit := do
  let saved ← get
  let before ← getEnv
  let pending ← pendingObligations
  let used? ← try
      modify fun state => { state with messages := {} }
      synchronously (withObligationVariables pending declare)
      if (← get).messages.hasErrors then pure none
      else
        let env ← getEnv
        let added := env.constants.map₂.foldl (fun acc name info =>
          if before.contains name then acc else acc.push info) #[]
        let mut used : Array Name := #[]
        for info in added do
          for obligation in ← liftTermElabM (usedObligationArguments info) do
            unless used.contains obligation do used := used.push obligation
        pure (some used)
    catch exception =>
      if exception.isInterrupt then throw exception
      pure none
  set saved
  match used? with
  | some used =>
    if used.isEmpty then declare
    else withObligationVariables (pending.filter used.contains) declare
  | none =>
    unless ← attempt declare do
      withObligationVariables pending declare

/-- 宣言の引数 binders と型 type が、証明を与えていない証明責務を使うか。
    証明責務を使える状態で読んで確かめる。読めなければ、使わないとする（エラーは通常の展開が報告する）。 -/
def headerUsesObligations (binders : Array Syntax) (type : Syntax) : CommandElabM Bool := do
  let saved ← get
  let pending ← pendingObligations
  try
    runTermElabM fun _ =>
      withObligations pending.toList fun laws =>
        Term.withoutErrToSorry <| Term.withAutoBoundImplicit <| Term.elabBinders binders fun xs => do
          let type ← Term.elabType type
          Term.synthesizeSyntheticMVarsNoPostponing
          let mut terms := #[← instantiateMVars type]
          for x in xs do
            terms := terms.push (← instantiateMVars (← Meta.inferType x))
          return !(← usedOf laws terms).isEmpty
  catch exception =>
    if exception.isInterrupt then throw exception
    return false
  finally
    set saved

/-- mutual の中の宣言にも、証明を与えていない証明責務を引き継がせる。
    通常の展開だけだと、証明責務をもつ instance が解決の候補から外れ、別の instance で読まれうる。
    （このモジュールの中の宣言に効かないよう、トップレベルの宣言の展開は、ファイルの最後に置く。） -/
@[command_elab Lean.Parser.Command.mutual] def elaborateDeferredMutual : CommandElab := fun stx => do
  if (← pendingObligations).isEmpty then throwUnsupportedSyntax
  elaborateInheriting (Lean.Elab.Command.elabMutual stx)

/-- トップレベルの宣言を、証明責務を引数にして宣言する。

    - 証明の穴がある theorem と def は、証明責務を引数にする展開に回す。
    - 証明を与えていない証明責務がなければ、何もせず、Lean の通常の展開に任せる。
    - あれば、宣言がそれを使いうる。そのときは、証明責務を使える状態で先に読む。
      使えない状態で先に読むと、証明責務をもつ instance が解決の候補から外れ、宣言が別の instance で
      読まれうる（例えば、ℕ の上に定めた圏の代わりに、ℕ の順序の圏が選ばれる）。
      - theorem は、引数と型が証明責務を使うなら、証明責務を引数にする展開に回す。
        使わなければ、通常の展開を試す。instance の不足で読めなければ、本体が証明責務を使うので、
        証明責務を引数にする展開に回す。修飾子や属性の付いた theorem は、証明責務を section の変数にして
        二度読む（elaborateInheriting）。
      - theorem 以外（def、instance、structure など）は、証明責務を section の変数にして読む。
        Lean は、宣言が使った変数だけを宣言の引数にする。読めなければ、通常の展開でエラーを報告する。 -/
@[command_elab Lean.Parser.Command.declaration] def elaborateDeferredTopLevel : CommandElab := fun stx => do
  let threaded (name : Ident) (binders : Array Syntax) (type body : Syntax)
      (doc? : Option (TSyntax ``Parser.Command.docComment)) (isTheorem reducible : Bool) :
      CommandElabM Unit := do
    let declName := (← getCurrNamespace) ++ name.getId
    withRef name do
      elaborateThreaded declName name binders type body isTheorem reducible
    if let some doc := doc? then
      addDocStringCore declName (← getDocStringText doc)
  match stx with
  | `(command| $[$doc?:docComment]? theorem $name:ident $binders:bracketedBinder* : $type := $body) =>
    let binders := binders.map (·.raw)
    if hasHole (mkNullNode (binders ++ #[type.raw, body.raw])) then
      threaded name binders type body doc? true true
    else if (← pendingObligations).isEmpty then throwUnsupportedSyntax
    else if ← headerUsesObligations binders type then threaded name binders type body doc? true true
    else if let some log ← attemptLog (elabDeclaration stx) then
      -- エラーは、通常の展開にもう一度任せて報告させる
      if ← lacksInstance log then
        unless ← attempt (threaded name binders type body doc? true true) do throwUnsupportedSyntax
      else throwUnsupportedSyntax
  | `(command| $[$doc?:docComment]? def $name:ident $binders:bracketedBinder* : $type := $body) =>
    let binders := binders.map (·.raw)
    if hasHole (mkNullNode (binders ++ #[type.raw, body.raw])) then
      threaded name binders type body doc? false true
    else if (← pendingObligations).isEmpty then throwUnsupportedSyntax
    else
      let withVariables := withPendingVariables (elabDeclaration stx)
      unless ← attempt withVariables do
        -- 宇宙多相の証明責務を、宣言したときと違う宇宙で使う def は、こちらで読める
        unless ← attempt (threaded name binders type body doc? false false) do
          unless ← attempt (elabDeclaration stx) do
            withVariables
  | _ =>
    let kind := stx[1].getKind
    if hasDeferred stx &&
        (kind == ``Lean.Parser.Command.theorem || kind == ``Lean.Parser.Command.definition) then
      -- 上の二つの形に合わない theorem と def。宣言はエラーから回復した形で残し、理由を一度だけ報告する。
      let saved := (← get).messages
      try synchronously (elabDeclaration stx) catch exception =>
        if exception.isInterrupt then throw exception
      modify fun state => { state with messages := saved }
      logErrorAt stx[1][1] m!"deferred を含むトップレベルの theorem と def は、theorem 名前 引数 : 型 := 本体 の形で書く（修飾子、属性、宣言名に付ける宇宙変数 f.\{u}、型の省略、パターンマッチによる定義には対応していない）。属性は、後から attribute [simp] 名前 のように付ける"
      return
    if (← pendingObligations).isEmpty then throwUnsupportedSyntax
    if stx[1].isOfKind ``Lean.Parser.Command.theorem then
      elaborateInheriting (elabDeclaration stx)
      return
    preferWithObligations (withPendingVariables (elabDeclaration stx)) (elabDeclaration stx)

end ObjectClass
