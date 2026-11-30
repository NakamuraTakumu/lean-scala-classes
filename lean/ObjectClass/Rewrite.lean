import ObjectClass.Syntax

open Lean Elab Command Parser.Command

namespace ObjectClass

/-! クラス本体の構文の書き換え：instance の差し込み、メソッドの let、外側のクラスからの取り込み。 -/

inductive MemberKind where
  | parameter
  /-- インスタンス引数 [T]。名前では参照しない。 -/
  | instance
  | field
  | method
  deriving BEq

/-- 内部クラスから C.self.x として参照できる、外側のクラスのメンバー。 -/
structure OuterMember where
  name : Name
  kind : MemberKind
  /-- 依存するメンバーを探す構文。同じクラスのフィールドとメソッドは self.x、引数は x で参照する。 -/
  parts : Array Syntax
  /-- 引数とフィールドの型。内部クラスが取り込むときの引数の型になる。 -/
  type : Term

structure Method where
  name : Ident
  binders : Array (TSyntax ``Parser.Term.bracketedBinder)
  resultType : Term
  body : Term
  /-- 補助の定義の名前。メソッドと同じ本体を、使う引数とフィールドだけの関数として定義する。 -/
  impl : Name
  /-- 補助の定義が取る、クラスの引数とフィールド。宣言の順に並べる。 -/
  dependencies : Array OuterMember
  /-- lemma で宣言したか。本物のメソッドを theorem にする。 -/
  isLemma : Bool
  /-- 補助の定義があるか。本体の誤りから回復した宣言も、補助の定義として使う。 -/
  hasImpl : Bool
  /-- 補助の定義が本体のエラーを報告したか。報告したなら、本物のメソッドは同じエラーを報告しない。 -/
  reported : Bool
  /-- 構造体の後でなければ決まらないか。証明の穴があるとき、クラスの値そのものを使うとき、そのような先行メソッドを
      使うとき。そのメソッドには補助の定義を作らない（証明の穴については、証明責務の命題が、self ではなく
      フィールドの値についてのものになり、メソッドの証明責務と食い違うため）。
      そのメソッドは、フィールドの型からは使えず、それを使う内部クラスは外側の値を引数に取る。 -/
  postponed : Bool := false
  /-- 補助の定義の先頭に並ぶ、証明責務の引数の数。 -/
  obligations : Nat := 0

/-- 内部クラスから見た外側のクラス。メンバーは内部クラスより前に宣言したものだけである。 -/
structure Outer where
  name : Name
  /-- 外側の値を表す名前 C.self。 -/
  selfName : Name
  members : Array OuterMember
  methods : Array Method

/-- 型 type の先頭に並ぶ let と letI を、本体 body にも付ける。 -/
partial def withSameLets (type body : Syntax) : Syntax :=
  if type.isOfKind ``Parser.Term.letI || type.isOfKind ``Parser.Term.«let» then
    type.setArg (type.getNumArgs - 1) (withSameLets type[type.getNumArgs - 1] body)
  else body

/-- 先行する実装を、後続の型や本体で使えるようにする。 -/
def withInstances (instances : Array Name) (body : Syntax) : CommandElabM Syntax := do
  let mut result : Term := ⟨body⟩
  for instanceName in instances.reverse do
    let value := mkIdent instanceName
    result ← `(letI inst := $value; $result)
  return result.raw

/-- 引数の型を f で書き換える。 -/
def mapBinderType (f : Syntax → CommandElabM Syntax) (binder : Syntax) :
    CommandElabM Syntax := do
  if binder.isOfKind ``Parser.Term.explicitBinder || binder.isOfKind ``Parser.Term.implicitBinder ||
      binder.isOfKind ``Parser.Term.strictImplicitBinder then
    if binder[2].getNumArgs == 2 then
      return binder.setArg 2 (binder[2].setArg 1 (← f binder[2][1]))
    return binder
  else if binder.isOfKind ``Parser.Term.instBinder then
    return binder.setArg 2 (← f binder[2])
  else
    return binder

/-- 引数の型に、先行する実装を使えるようにする。 -/
def binderWithInstances (instances : Array Name) (binder : Syntax) :
    CommandElabM Syntax :=
  mapBinderType (withInstances instances) binder

/-- 内部クラスのメンバーの型と本体で、外側の実装を使えるようにする。さらに内側のクラスにも適用する。 -/
partial def memberWithInstances (instances : Array Name) (member : Syntax) :
    CommandElabM Syntax := do
  if instances.isEmpty then return member
  if member[1].isToken "field" then
    if member[3].getNumArgs == 2 then
      return member.setArg 3 (member[3].setArg 1 (← withInstances instances member[3][1]))
    return member
  else if member[1].isToken "def" then
    let binders ← member[3].getArgs.mapM (binderWithInstances instances)
    let mut result := member.setArg 3 (mkNullNode binders)
    if result[4].getNumArgs == 2 then
      result := result.setArg 4 (result[4].setArg 1 (← withInstances instances result[4][1]))
    return result.setArg 6 (← withInstances instances result[6])
  else if isClassKeyword member[0] then
    -- 子は、class、名前、引数、[implements、ヘッダー、]「:」、メンバーの順に並ぶ。
    let hasHeader := member.getNumArgs == 7
    let membersIndex := if hasHeader then 6 else 4
    let mut result := member
    if hasHeader then
      let header ← member[4].getArgs.mapM fun entry =>
        if entry.isAtom then pure entry else withInstances instances entry
      result := result.setArg 4 (mkNullNode header)
    let inner ← member[membersIndex].getArgs.mapM (memberWithInstances instances)
    return result.setArg membersIndex (mkNullNode inner)
  else
    return member

/-- pre.x を rename x として読む。フィールドの型では self.x を、先行フィールドまたはメソッド x とする。 -/
def renamePrefix (pre : Name) (rename : Name → Name) (stx : Syntax) : Syntax :=
  stx.rewriteBottomUp fun node =>
    if node.isIdent && pre.isPrefixOf node.getId && node.getId != pre then
      mkIdentFrom node (rename (node.getId.replacePrefix pre .anonymous))
    else node

/-- self.method、または self.method.x という参照を探す。 -/
partial def refersTo (name : Name) (stx : Syntax) : Bool :=
  (stx.isIdent && name.isPrefixOf stx.getId) || stx.getArgs.any (refersTo name)

/-- 型や本体の中の pre.x を rename x と読み、参照するメソッド m を let rename m で束縛する。
    補助の定義があるメソッドは、その適用を束縛する。argument は、補助の定義に渡す引数とフィールドの書き方である。
    補助の定義がないメソッドは本体を書き写す。書き写した本体が参照するメソッドも、本体を書き写す。
    書き写す本体は、同じクラスのメンバーを self.x で参照する。 -/
def withMethods (methods : Array Method) (term : Term) (pre : Name)
    (rename : Name → Name) (argument : OuterMember → CommandElabM Term) : CommandElabM Term := do
  let mut result : Term := ⟨renamePrefix pre rename term.raw⟩
  let mut copied : Array Syntax := #[]
  for method in methods.reverse do
    let fromCopies := copied.any (refersTo (`self ++ method.name.getId))
    if fromCopies || refersTo (pre ++ method.name.getId) term.raw then
      let name := mkIdent (rename method.name.getId)
      if method.hasImpl && !fromCopies then
        -- 補助の定義の証明責務の引数は、推論させる。
        let obligations : Array Term := Array.replicate method.obligations (← `(_))
        let arguments := obligations ++ (← method.dependencies.mapM argument)
        result ← `(let $name:ident := @$(mkIdent (`_root_ ++ method.impl)) $arguments*; $result)
      else
        copied := copied ++ method.binders.map (·.raw) ++ #[method.resultType.raw, method.body.raw]
        let binders := method.binders.map fun binder => ⟨renamePrefix `self rename binder.raw⟩
        let resultType : Term := ⟨renamePrefix `self rename method.resultType.raw⟩
        let body : Term := ⟨renamePrefix `self rename method.body.raw⟩
        result ← `(let $name $binders* : $resultType := $body; $result)
  return result

/-- 補助の定義に渡す、このクラスの引数とフィールド。fieldName はフィールドの名前の読み方である。
    インスタンス引数は推論させる。値は、暗黙の引数を補わずに渡す（型が `∀ {x}, …` の形のフィールドを、
    名前だけで渡すと、Lean が暗黙の引数を補ってしまい、型が合わなくなる）。 -/
def ownArgument (fieldName : Name → Name) (member : OuterMember) : CommandElabM Term :=
  match member.kind with
  | .instance => `(_)
  | .field => `(@$(mkIdent (fieldName member.name)))
  | _ => `(@$(mkIdent member.name))

/-- 外側への参照 C.self.x を、取り込んだ引数 x に置き換え、外側のメソッドを補助の定義の適用の let にする。
    外側の引数とフィールドは取り込んだ引数なので、補助の定義にも名前で渡す。letName は let の名前の付け方である。 -/
def withOuters (outers : Array Outer) (term : Term) (letName : Name → Name := id) :
    CommandElabM Term :=
  outers.foldrM (fun outer result =>
    withMethods outer.methods result outer.selfName
      (fun x => if outer.methods.any (·.name.getId == x.getRoot) then letName x else x)
      (ownArgument id))
    term

/-- 構文 stx が、外側のクラス outer のメンバー member を参照するか。stx は owner の本体の一部である。 -/
def Outer.isReferenced (outer : Outer) (member : OuterMember) (owner : Name)
    (stx : Syntax) : Bool :=
  refersTo (outer.selfName ++ member.name) stx ||
    owner == outer.name && refersTo
      (if member.kind == .parameter then member.name else `self ++ member.name) stx

/-- 内部クラス owner の構文が直接または間接に参照する、外側の引数とフィールド。外側のものから順に並べる。 -/
def captures (outers : Array Outer) (owner : Name) (stx : Syntax) :
    Array (Outer × OuterMember) := Id.run do
  let mut pieces := #[(owner, stx)]
  let mut result := #[]
  for outer in outers.reverse do
    let mut found := #[]
    for member in outer.members.reverse do
      if member.kind == .instance then continue
      if pieces.any fun (owner, stx) => outer.isReferenced member owner stx then
        pieces := pieces ++ member.parts.map ((outer.name, ·))
        if member.kind != .method then
          found := found.push member.name
    -- インスタンス引数は、その型が取り込む引数を参照するときに取り込む。
    let ordered := outer.members.filter fun member =>
      match member.kind with
      | .method => false
      | .instance => found.any fun name => member.parts.any (refersTo name)
      | _ => found.contains member.name
    result := ordered.map ((outer, ·)) ++ result
  return result

/-- クラス current の構文 stx が直接または間接に参照する、current の引数とフィールド。宣言の順に並べる。
    外側のクラスのメンバーは、current が取り込んだ引数として数える。
    インスタンス引数は、参照しない引数に依存しなければ含める。 -/
def dependencies (outers : Array Outer) (current : Outer) (stx : Syntax) :
    Array OuterMember :=
  let found := captures (outers.push current) current.name stx
  let names := found.filterMap fun (_, member) =>
    if member.kind == .instance then none else some member.name
  let parameters := current.members.filterMap fun member =>
    if member.kind == .parameter then some member.name else none
  current.members.filter fun member =>
    match member.kind with
    | .method => false
    | .instance => parameters.all fun name =>
        names.contains name || !member.parts.any (refersTo name)
    | _ => names.contains member.name

/-- 引数 binders を、型 type の前の ∀ に並べる。 -/
def forallBinders (binders : Array (TSyntax ``Parser.Term.bracketedBinder)) (type : Term) :
    CommandElabM Term := do
  if binders.isEmpty then return type
  let template ← `(∀ x, $type)
  return ⟨template.raw.setArg 1 (mkNullNode (binders.map (·.raw)))⟩

/-- 引数 binders を、本体 body の前の fun に並べる。 -/
def funBinders (binders : Array (TSyntax ``Parser.Term.bracketedBinder)) (body : Term) :
    CommandElabM Term := do
  if binders.isEmpty then return body
  let template ← `(fun x => $body)
  return ⟨template.raw.setArg 1 (template.raw[1].setArg 0 (mkNullNode (binders.map (·.raw))))⟩

/-- 外側の値を引数に取る内部クラス D の構文で、外側のクラス C への参照 C.self.x を読み替える。
    C の引数 x は、D が同じ名前で受け取る引数として読む。
    C のフィールドとメソッドと、C の値そのもの（C.self）は、D の引数 value を通して読む。
    D の内部クラスの中（inner）では、D の引数を D.self.x と書くので、その形にする。innerSelf は D.self である。 -/
partial def readOuterByValue (selfName value innerSelf : Name) (parameters : Array Name)
    (inner : Bool) (stx : Syntax) : Syntax :=
  match stx with
  | .ident .. =>
    if selfName.isPrefixOf stx.getId then
      let rest := stx.getId.replacePrefix selfName .anonymous
      let target :=
        if !rest.isAnonymous && parameters.contains rest.getRoot then rest else value ++ rest
      mkIdentFrom stx (if inner then innerSelf ++ target else target)
    else stx
  | .node info kind arguments =>
    let inner := inner || kind == ``nestedClass || kind == ``nestedClassImplements
    .node info kind (arguments.map (readOuterByValue selfName value innerSelf parameters inner))
  | _ => stx

/-- 外側のクラスの先行メンバーを指さない C.self.x を報告する。外側の値そのもの（C.self）は参照できる。 -/
def checkOuterReferences (outers : Array Outer) (stx : Syntax) : CommandElabM Unit := do
  for node in stx.topDown do
    for outer in outers do
      if node.isIdent && outer.selfName.isPrefixOf node.getId && node.getId != outer.selfName then
        let rest := node.getId.replacePrefix outer.selfName .anonymous
        unless outer.members.any (·.name == rest.getRoot) do
          throwErrorAt node
            "'{node.getId}' does not refer to a preceding member of the outer class '{outer.name}'"

/-- 外側の値を取り込む内部クラス D を、メソッド self.D として読む。 -/
def applyNested (applications : Array (Name × Term)) (stx : Syntax) : Syntax :=
  stx.rewriteBottomUp fun node =>
    match applications.find? (node.isIdent && node.getId == ·.1) with
    | some (_, application) => application
    | none => node

end ObjectClass
