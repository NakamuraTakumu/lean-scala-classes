import ObjectClass.Method
import ObjectClass.Implements
import ObjectClass.Private
import ObjectClass.Resolve
import ObjectClass.Fill
import ObjectClass.Order

open Lean Elab Command Parser.Command

namespace ObjectClass

/-!
クラスの展開。次の順に進む。

1. 引数を読む（`addParameter`）。
2. メンバーを並びの順に読む（`elaborateMember`）。
   内部クラスと static def はその場で宣言し、フィールドは構造体の宣言にためる。
   メソッドは補助の定義 `m._impl` だけを宣言し、メソッドそのものの宣言は構造体の後に回す。
   メンバーを一つ読むたびに、フィールドがそろった implements の型の値 `toX` をメソッドとして足す
   （`completeImplementations`）。
3. 構造体を宣言する（`declareStructure`）。
4. メソッドを宣言する（`declareMethods`）。
5. implements の型の値 `C.toX` を宣言し、型クラスなら instance にする（`declareImplementations`）。
6. prop と lemma の使い分けと、private の参照を調べる（`checkMembers`）。
-/

/-- 宣言 constant の型から引数を除いた型が命題かどうかを、宣言のキーワードと照らし合わせる。
    命題なら propositionKeyword、命題でなければ dataKeyword で宣言する。 -/
def checkProposition (constant : Name) (ref : Syntax) (isProposition : Bool)
    (dataKeyword propositionKeyword : String) : CommandElabM Unit := do
  let some info := (← getEnv).find? constant | return
  let proposition ← liftTermElabM do
    Meta.forallTelescopeReducing info.type fun _ result => Meta.isProp result
  if proposition && !isProposition then
    logErrorAt ref m!"The type of '{ref}' is a proposition; declare it with '{propositionKeyword}' instead of '{dataKeyword}'"
  else if !proposition && isProposition then
    logErrorAt ref m!"The type of '{ref}' is not a proposition; declare it with '{dataKeyword}' instead of '{propositionKeyword}'"

/-- implements の型クラス X の値の名前 toX。 -/
def implementationName (implementedName : Name) : Name :=
  Name.mkSimple ("to" ++ implementedName.getString!)

/-- implements の型 type の値 toX の本体。entries は、値に書くフィールドの名前と、省いた法則かどうかの組である。
    override したフィールドには、self のメンバーを暗黙の引数を補わずに渡す。
    省いた法則は、fill があればその証明で、なければ deferred で埋める（証明責務になる）。
    valueConstant は値 toX の定数の名前で、fill のキーの接頭辞である。
    型の中で使える instance は、本体でも使えるようにする。 -/
def implementationBody (type : Term) (entries : Array (Ident × Bool)) (valueConstant : Name) :
    CommandElabM Term := do
  let values ← entries.mapM fun (fieldName, isOmitted) => do
    let value ← if isOmitted then
        match ← implementationFill valueConstant fieldName.getId type with
        | some filled => pure ⟨filled⟩
        | none => `(deferred)
      else `(@$(mkIdent (`self ++ fieldName.getId)))
    `(Parser.Term.structInstField| $fieldName:ident := $value)
  return ⟨withSameLets type.raw (← `({ $[$values:structInstField],* }))⟩

/-- implements の型のうち、値 toX をまだ作っていないもの。 -/
structure PendingImplementation where
  type : Term
  /-- 構文から決めた値の名前 toX。 -/
  written : Option Name
  /-- 型の構造体の名前と、そのフィールドの名前。型を読めるまでは none。 -/
  resolved : Option (Name × Array Name)

/-- 本体で作った instance（実装 toX か instance def）。外の instance との食い違いを確かめるために覚えておく。 -/
structure MadeInstance where
  /-- instance になるメソッドの名前。 -/
  name : Ident
  /-- 知らせるときの型。 -/
  shown : Syntax
  /-- 直し方で示す、クラスの instance ができる場所（「… の後」の「…」）。 -/
  place : String
  /-- 作る前に読んだメンバーの数（outerMembers の数）。 -/
  before : Nat
  /-- 作る前に、後続のメンバーで instance として使えた値の名前。 -/
  instancesBefore : Array Name
  /-- 作るのに使った構文（実装 toX の型と本体か、instance def の引数と型と本体）。 -/
  used : Array Syntax

/-- 内部クラスの引数とヘッダーとメンバー。 -/
abbrev NestedParts := Array (TSyntax `classParameter) × Array Term × Array (TSyntax `member)

/-- メソッドの引数と型と本体。 -/
abbrev Rewrapped := Array (TSyntax ``Parser.Term.bracketedBinder) × Term × Term

/-- 一つのクラスを展開する間、変わらないもの。 -/
structure ClassContext where
  /-- クラスの名前。static def と内部クラスは、この名前空間に置く。 -/
  name : Ident
  /-- 生成する構造体の名前。フィールドとメソッドは、この名前空間に置く。 -/
  structureName : Ident
  /-- 外側のクラス。外側から順に並ぶ。 -/
  outers : Array Outer
  /-- implements に並べた型。 -/
  header : Array Term
  /-- private を付けた内部クラスの名前。 -/
  privateClasses : NameSet
  /-- クラスの名前空間。 -/
  namespaceName : Name
  /-- 内部クラスからこのクラスの値を指す名前 C.self。 -/
  selfName : Name
  /-- 本体のどこかで override するメンバーの名前。override しない命題のフィールドは deferred で埋める。 -/
  plannedOverrides : Array Name
  /-- trait（型クラス）か。構造体を Lean の class として宣言し、メソッドの self を instance の引数にする。 -/
  isTrait : Bool := false
  /-- 値をもたないクラス（trait でなく、本体に field も prop もない）か。メソッドと実装は self を取らない。 -/
  fieldless : Bool := false

/-- メンバーを読み進める間に増えていくもの。 -/
structure ClassState where
  /-- 構造体の引数。 -/
  classBinders : Array (TSyntax ``Parser.Term.bracketedBinder) := #[]
  /-- メソッドの、クラスの引数にあたる引数（すべて暗黙かインスタンス）。 -/
  methodParameters : Array (TSyntax ``Parser.Term.bracketedBinder) := #[]
  /-- self の型に渡す引数。暗黙の引数も名前で渡し、インスタンス引数は推論させる。 -/
  selfArguments : Array Term := #[]
  /-- 内部クラスから参照できるメンバー（引数、フィールド、メソッド）。 -/
  outerMembers : Array OuterMember := #[]
  /-- 構造体のフィールド。 -/
  fields : Array (TSyntax ``Parser.Command.structSimpleBinder) := #[]
  /-- メソッド。構造体の後で、この順に宣言する。 -/
  methods : Array Method := #[]
  privateMethods : Array Name := #[]
  /-- 宣言したフィールドと、private かどうか、prop で宣言したかどうか。 -/
  declaredFields : Array (Ident × Bool × Bool) := #[]
  /-- 本体に書いたメソッドと、lemma で宣言したかどうか。 -/
  declaredMethods : Array (Ident × Bool) := #[]
  /-- static def の定数と名前と、static lemma で宣言したかどうか。 -/
  staticDefs : Array (Name × Ident × Bool) := #[]
  /-- override したメンバー。 -/
  overrides : Array Ident := #[]
  /-- implements の型のうち、値 toX をまだ作っていないもの。implements の順に並ぶ。 -/
  pending : Array PendingImplementation := #[]
  /-- 後続のメンバーで instance として使える値 self.toX の名前 toX。 -/
  availableInstances : Array Name := #[]
  /-- instance def で宣言したメソッド。availableInstances にも入る。構造体の後で、型が型クラスであることを
      確かめ、クラスの外向けに instance として登録する。 -/
  instanceMethods : Array Ident := #[]
  /-- 外側の値を取り込む内部クラス D を読む形。フィールドの型では、構造体 D.Class への適用とする。 -/
  fieldApplications : Array (Name × Term) := #[]
  /-- メソッドでは self.D とする。 -/
  methodApplications : Array (Name × Term) := #[]
  /-- 後続の内部クラスでは、C.self.x を渡した D.Class への適用とする。 -/
  siblingApplications : Array (Name × Term) := #[]
  /-- 外側の値を引数に取る内部クラスの名前。フィールドの型では使えない。 -/
  valueClasses : Array Name := #[]
  /-- 外側の値を引数に取る内部クラスと、クラス自身を使う static def の宣言。構造体の後で、methods の同じ番号の
      メソッドの直前に宣言する。引数は self の型である。 -/
  lateClasses : Array (Nat × (Option (Array Name) → Term → CommandElabM Unit)) := #[]
  /-- クラス自身を使う static def の名前。構造体の後で宣言するので、フィールドの型では使えない。 -/
  lateStatics : Array Name := #[]
  /-- 本体で作った instance。読んだ順に並ぶ。 -/
  madeInstances : Array MadeInstance := #[]
  /-- 本体に書いたメソッドを、与えた instance の値を使える形で読み直す。構造体の後で決まるメソッドが、読んだ位置の
      instance では宣言できないとき、本体でできたすべての instance を使える形で読み直すために使う。 -/
  rewraps : Array (Name × (Array Name → CommandElabM Rewrapped)) := #[]

abbrev ClassM := ReaderT ClassContext (StateT ClassState CommandElabM)

/-- 展開しているクラスを、内部クラスとメソッドから見た外側のクラスとして表す。 -/
def currentOuter : ClassM Outer := do
  let context ← read
  let state ← get
  return ⟨context.name.getId, context.selfName, state.outerMembers, state.methods⟩

/-- 生成する構造体の定数の名前。 -/
def structureConstant : ClassM Name := do
  return (← getCurrNamespace) ++ (← read).structureName.getId

/-- 構文 stx の中で、pre.x の形で参照している名前 x（先頭の部分だけ）。 -/
partial def referencedAfter (pre : Name) (stx : Syntax) : Array Name :=
  if stx.isIdent then
    if pre.isPrefixOf stx.getId && stx.getId != pre then
      #[(stx.getId.replacePrefix pre .anonymous).getRoot]
    else #[]
  else stx.getArgs.flatMap (referencedAfter pre)

/-- まだ作っていない実装 toX を、構文 stx が pre.toX の形で使っていれば、エラーにする。 -/
def checkImplementationUse (pre : Name) (stx : Syntax) : ClassM Unit := do
  for entry in (← get).pending do
    let some valueName := entry.written | continue
    let some node := stx.find? fun node =>
      node.isIdent && (pre ++ valueName).isPrefixOf node.getId | continue
    let position := m!"実装 {valueName} は、ここではまだ使えない。{valueName} は、型 {entry.type} のフィールドのうち本体で override するものをすべて与えた直後にできるメンバーで、それより後のメンバーと内部クラスから使える。"
    let earlier := (← get).pending.takeWhile fun other => other.type != entry.type
    if earlier.isEmpty then
      throwErrorAt node m!"{position}フィールドを一つも override しない型の実装は、本体の後で作るので、クラスの外でだけ使える"
    else
      let types := MessageData.joinSep (earlier.map fun other => m!"{other.type}").toList "、"
      throwErrorAt node m!"{position}ただし、実装は implements に並べた順に作るので、先に並べた型（{types}）の実装ができるまで、{valueName} もできない。フィールドを一つも override しない型の実装は本体の後で作るので、そのような型は implements の最後に並べる"

/-- メソッドを足す。補助の定義 m._impl をここで宣言し、メソッドそのものは構造体の後で宣言する。 -/
def pushMethod (method : Ident) (binders : Array (TSyntax ``Parser.Term.bracketedBinder))
    (type body : Term) (isLemma : Bool := false) : ClassM Unit := do
  let context ← read
  let added ← addMethod context.outers (← currentOuter) context.structureName.getId
    method binders type body isLemma (← get).lateStatics
  modify fun state => { state with methods := state.methods.push added }

/-- クラスの引数を一つ読む。
    引数の型でも、外側への参照を取り込んだ引数と外側のメソッドの let に置き換える。 -/
def addParameter (parameter : TSyntax `classParameter) : ClassM Unit := do
  let outers := (← read).outers
  let record (name : Name) (kind : MemberKind) (type expanded : Term)
      (classBinder methodBinder : TSyntax ``Parser.Term.bracketedBinder) (argument : Term) :
      ClassM Unit :=
    modify fun state => { state with
      classBinders := state.classBinders.push classBinder
      methodParameters := state.methodParameters.push methodBinder
      selfArguments := state.selfArguments.push argument
      outerMembers := state.outerMembers.push ⟨name, kind, #[type], expanded⟩ }
  match parameter with
  | `(classParameter| ($parameterName:ident : $type:term)) =>
    let expanded ← withOuters outers type
    record parameterName.getId .parameter type expanded
      (← `(bracketedBinder| ($parameterName : $expanded)))
      (← `(bracketedBinder| {$parameterName : $expanded})) (← `(@$parameterName))
  | `(classParameter| {$parameterName:ident : $type:term}) =>
    let expanded ← withOuters outers type
    record parameterName.getId .parameter type expanded
      (← `(bracketedBinder| {$parameterName : $expanded}))
      (← `(bracketedBinder| {$parameterName : $expanded})) (← `(@$parameterName))
  | `(classParameter| [$type:term]) =>
    let expanded ← withOuters outers type
    record (.mkNum `instance (← get).outerMembers.size) .instance type expanded
      (← `(bracketedBinder| [$expanded])) (← `(bracketedBinder| [$expanded])) (← `(_))
  | _ => throwUnsupportedSyntax

/-- static def を、クラスの名前空間に宣言する。 -/
def declareStaticDef (modifiers : Array (TSyntax `memberModifier)) (functionName : Ident)
    (binders : Array (TSyntax ``Parser.Term.bracketedBinder)) (type body : Term) :
    ClassM Unit := do
  let context ← read
  let (isPrivate, isOverride, isLemma, isInstance) ← readModifiers modifiers
  if isOverride then
    throwErrorAt functionName "A static def cannot be override"
  if isInstance then
    throwErrorAt functionName "instance は、def と lemma にだけ付けられる（static def には付けられない）"
  let qualifiedName := mkIdentFrom functionName (context.name.getId ++ functionName.getId)
  let constant := (← getCurrNamespace) ++ qualifiedName.getId
  let parts := binders.map (·.raw) ++ #[type.raw, body.raw]
  let declare : CommandElabM Unit := withRef functionName do
    routeDeclaration (hasHole (mkNullNode parts) (ellipsis := true))
      (elaborateThreaded constant functionName (binders.map (·.raw)) type body isLemma)
      (do
        if isLemma then
          elabCommand (← `(command| theorem $qualifiedName:ident $binders* : $type := $body))
        else
          elabCommand (← `(command| @[reducible]
            def $qualifiedName:ident $binders* : $type := $body)))
  -- クラス自身か、クラス自身を使う static def を使うものは、構造体の後で、並びの位置で宣言する。
  let state ← get
  if namesClass context.name.getId (mkNullNode parts) ||
      refersToStatic context.name.getId state.lateStatics (mkNullNode parts) then
    modify fun state => { state with
      lateClasses := state.lateClasses.push (state.methods.size, fun _ _ => declare)
      lateStatics := state.lateStatics.push functionName.getId }
  else
    declare
  if isPrivate then
    modifyEnv (privateMemberExt.addEntry · (constant, context.namespaceName))
  modify fun state => { state with
    staticDefs := state.staticDefs.push (constant, functionName, isLemma) }

/-- フィールドを、構造体の宣言にためる。 -/
def addField (modifiers : Array (TSyntax `memberModifier)) (fieldName : Ident)
    (declaredType : Option Term) : ClassM Unit := do
  let context ← read
  let (isPrivate, isOverride, isProposition, isInstance) ← readModifiers modifiers
  if isInstance then
    throwErrorAt fieldName "instance は、def と lemma にだけ付けられる（フィールドには付けられない）"
  if isOverride then
    modify fun state => { state with overrides := state.overrides.push fieldName }
  -- override したフィールドの型は、省略すると型クラスのフィールドの型になる。
  let type ← match declaredType with
    | some type => pure type
    | none =>
      if isOverride then `(override_type% [$(context.header),*] $fieldName)
      else throwErrorAt fieldName "Specify the type of '{fieldName}'"
  checkImplementationUse `self type.raw
  let state ← get
  for valueClass in state.valueClasses do
    if (type.raw.find? fun node => node.isIdent && node.getId == valueClass).isSome then
      throwErrorAt fieldName m!"内部クラス {valueClass} は、フィールドの型では使えない（{valueClass} は、構造体の後で決まる外側のメンバーか、外側の値そのものを使うので、外側の構造体の後で宣言する）"
  -- フィールドの型で使う値は、構造体より前に決まらなければならない。
  -- 法則を省いた実装 toX は、後続のメンバーの instance になるが、値は構造体の後で決まる。
  -- フィールドの型が toX を使うかどうかは構文からは分からず、toX を外して読むと別の instance に
  -- 解決されうるので、後続のフィールドはすべて断る。
  if refersToStatic context.name.getId state.lateStatics type.raw then
    throwErrorAt fieldName m!"フィールド {fieldName} の型は、クラス自身を使う static def を使えない（その static def は、構造体の後で宣言する）"
  for method in state.methods do
    if method.postponed && state.instanceMethods.any (·.getId == method.name.getId) then
      throwErrorAt fieldName m!"フィールド {fieldName} は、instance def {method.name} の後には置けない（{method.name} は、証明を後回しにしたか、クラスの値そのもの（self）を使うので、値が構造体の後で決まり、フィールドの型では使えない）。フィールド（field, prop）は {method.name} より前に置く"
    if method.postponed && state.availableInstances.contains method.name.getId then
      throwErrorAt fieldName m!"フィールド {fieldName} は、法則を省いた実装 {method.name} の後には置けない（{method.name} は証明が要るので、値が構造体の後で決まり、フィールドの型では使えない）。フィールド（field, prop）は {method.name} が決まる前に置く。フィールドの型で {method.name} を使うには、実装するクラスを分け、その値をフィールドにもつクラスに書く"
    if method.postponed && refersTo (`self ++ method.name.getId) type.raw then
      throwErrorAt fieldName m!"フィールド {fieldName} の型は、メンバー {method.name} を使えない。{method.name} は、証明を後回しにしたか、クラスの値そのもの（self）を使うか、そのようなメンバーを使うので、構造体の後で決まる。フィールドの型で使う値は、構造体より前に決まらなければならない"
  let type : Term := ⟨← withInstances (state.availableInstances.map (`self ++ ·))
    (applyNested state.fieldApplications type.raw)⟩
  let expanded ← withOuters context.outers (← withMethods state.methods type `self id (ownArgument id))
  let binder ← `(structSimpleBinder| $fieldName:ident : $expanded:term)
  modify fun state => { state with
    fields := state.fields.push binder
    declaredFields := state.declaredFields.push (fieldName, isPrivate, isProposition)
    outerMembers := state.outerMembers.push ⟨fieldName.getId, .field, #[type], expanded⟩ }

/-- 本体に書いたメソッドを足す。 -/
def addMethodMember (modifiers : Array (TSyntax `memberModifier)) (method : Ident)
    (binders : Array (TSyntax ``Parser.Term.bracketedBinder)) (declaredType : Option Term)
    (body : Term) : ClassM Unit := do
  let (isPrivate, isOverride, isLemma, isInstance) ← readModifiers modifiers
  if isInstance && isOverride then
    throwErrorAt method "instance と override は、同時には付けられない（型クラスのフィールドの実装は、implements の型の実装 toX として instance になる）"
  -- 後続のメンバーには `letI inst := self.f` として渡す。暗黙の引数があると、ここで引数が補われて決まらない。
  if isInstance then
    for binder in binders do
      if binder.raw.isOfKind ``Parser.Term.implicitBinder ||
          binder.raw.isOfKind ``Parser.Term.strictImplicitBinder then
        throwErrorAt binder "instance def の引数は、(x : T) か [T] の形で書く（暗黙の引数 \{x : T} は使えない。instance を探すときは、明示の引数も型から決まる）"
  checkImplementationUse `self
    (mkNullNode (binders.map (·.raw) ++ declaredType.toArray.map (·.raw) ++ #[body.raw]))
  if isOverride then
    modify fun state => { state with overrides := state.overrides.push method }
  if isPrivate then
    modify fun state => { state with privateMethods := state.privateMethods.push method.getId }
  let state ← get
  let methodApplications := state.methodApplications
  if declaredType.isNone && !isOverride then
    throwErrorAt method "Specify the type of '{method}'"
  -- 引数と型と本体を、instance の値 instances を使える形にする。
  -- override したメソッドの型は、省略すると本体から推論する。
  let wrap (instances : Array Name) : CommandElabM Rewrapped := do
    let instances := instances.map (`self ++ ·)
    let mut wrappedBinders : Array (TSyntax ``Parser.Term.bracketedBinder) := #[]
    for binder in binders do
      wrappedBinders := wrappedBinders.push
        ⟨← binderWithInstances instances (applyNested methodApplications binder.raw)⟩
    let type : Term ← match declaredType with
      | some type => pure ⟨← withInstances instances (applyNested methodApplications type.raw)⟩
      | none => `(_)
    let body : Term := ⟨← withInstances instances (applyNested methodApplications body.raw)⟩
    return (wrappedBinders, type, body)
  let (binders, type, body) ← wrap state.availableInstances
  pushMethod method binders type body isLemma
  modify fun state => { state with rewraps := state.rewraps.push (method.getId, wrap) }
  -- instance def は、ここより後のメンバーと内部クラスで instance として働く（実装 toX と同じ扱い）。
  if isInstance then
    let shown ← match declaredType with
      | some declared => pure declared.raw
      | none => `(_)
    modify fun state => { state with
      madeInstances := state.madeInstances.push {
        name := method, shown, place := s!"instance def {method.getId} の", before := state.outerMembers.size
        instancesBefore := state.availableInstances
        used := binders.map (·.raw) ++ declaredType.toArray.map (·.raw) ++ #[body.raw] }
      availableInstances := state.availableInstances.push method.getId
      instanceMethods := state.instanceMethods.push method }
  modify fun state => { state with
    declaredMethods := state.declaredMethods.push (method, isLemma)
    outerMembers := state.outerMembers.push
      ⟨method.getId, .method, binders.map (·.raw) ++ #[type, body], type⟩ }

/-- 名前で書いていない implements の型（`F.Braided`、名前が曖昧な `Functor C D` など）を、先行メンバーの下で読み、
    構造体の名前とフィールドの名前を返す。まだ読めなければ none を返す。
    先行メンバーは、補助の定義と同じく、引数とフィールドを束縛し、メソッドを補助の定義の適用の let にして与える。
    構造体の後で決まるメソッド（証明を後回しにしたものなど）は、値がまだないので、その型の変数として束縛する。
    知りたいのは型の先頭の構造体だけで、それは値に依らない。
    型が、まだないメンバーか、クラスの値そのものを使うときは、ここでは読まない。 -/
def resolveInContext (type : Term) : ClassM (Option (Name × Array Name)) := do
  let context ← read
  let state ← get
  let current ← currentOuter
  let declared := state.outerMembers.map (·.name)
  unless (referencedAfter `self type.raw).all declared.contains do return none
  if refersToClass context.name.getId type.raw ||
      refersToStatic context.name.getId state.lateStatics type.raw then return none
  let type : Term := ⟨← withInstances (state.availableInstances.map (`self ++ ·)) type.raw⟩
  -- 型が直接または間接に使う、構造体の後で決まるメソッド。宣言の順に並べる。
  let mut assumed : Array Method := #[]
  let mut pieces : Array Syntax := #[type.raw]
  for method in state.methods.reverse do
    if method.postponed && pieces.any (refersTo (`self ++ method.name.getId)) then
      let signature := method.binders.map (·.raw) ++ #[method.resultType.raw]
      if method.resultType.raw.isOfKind ``Parser.Term.hole ||
          refersToClass context.name.getId (mkNullNode signature) then
        return none
      assumed := assumed.push method
      pieces := pieces ++ signature
  assumed := assumed.reverse
  let valued := current.methods.filter (!·.postponed)
  let outers := context.outers
  let read : CommandElabM (Option (Name × Array Name)) := withFreshMacroScope do
    let mainModule ← getMainModule
    let scope ← getCurrMacroScope
    let hide := fun (x : Name) => Lean.addMacroScope mainModule x scope
    let expand (term : Term) : CommandElabM Term := do
      withOuters outers (← withMethods valued term `self hide (ownArgument hide)) hide
    let mut binders : Array Syntax := #[]
    for member in dependencies outers current (mkNullNode pieces) do
      match member.kind with
      | .parameter =>
        binders := binders.push (← `(bracketedBinder| ($(mkIdent member.name) : $(member.type))))
      | .instance => binders := binders.push (← `(bracketedBinder| [$(member.type)]))
      | .field =>
        let fieldType ← expand ⟨member.parts[0]!⟩
        binders := binders.push (← `(bracketedBinder| ($(mkIdent (hide member.name)) : $fieldType)))
      | .method => pure ()
    for method in assumed do
      let methodType ← expand (← forallBinders method.binders method.resultType)
      binders := binders.push
        (← `(bracketedBinder| ($(mkIdent (hide method.name.getId)) : $methodType)))
    let expanded ← expand type
    let pending ← pendingObligations
    liftTermElabM do
      withObligations pending.toList fun _ =>
      Term.elabBinders binders fun _ => do
        let t ← Term.withoutErrToSorry (Term.elabType expanded)
        Term.synthesizeSyntheticMVarsNoPostponing
        let t ← Meta.whnfR (← instantiateMVars t)
        let env ← getEnv
        let some structureName := t.getAppFn.constName? | return none
        unless isStructure env structureName do return none
        return some (structureName,
          getStructureFieldsFlattened env structureName (includeSubobjectFields := false))
  -- 読めなかったときのメッセージは残さない。型の誤りは、本体の後で型を読むときに報告する。
  let saved ← getThe Command.State
  -- 書いた順によらずに読むときは、エラーが出た読みは、まだ読めないものとする（先に作る型の instance を待つ）。
  let independent ← reorderEnabled
  try
    modifyThe Command.State fun now => { now with messages := {} }
    let result ← withEnableInfoTree false read
    let failed := (← getThe Command.State).messages.hasErrors
    modifyThe Command.State fun now => { now with messages := saved.messages }
    if independent && failed then return none
    return result
  catch exception =>
    if exception.isInterrupt then throw exception
    set saved
    return none

/-- フィールドをすべて override した implements の型の値 toX を、メソッドとして作る。
    implements の順に作る。前の型の値がまだなら、後の型の値も待つ（後の型が前の instance を使いうるため）。 -/
def completeImplementations : ClassM Unit := do
  let context ← read
  let declared := (← get).overrides.map (·.getId)
  let mut stillPending := #[]
  let mut blocked := false
  -- 書いた順によらずに読むときは、先に並べた型を待たない（作れるようになったら作る）。
  let independent ← reorderEnabled
  for entry in (← get).pending do
    if independent then blocked := false
    let mut entry := entry
    if entry.resolved.isNone && !blocked then
      entry := { entry with resolved := ← resolveInContext entry.type }
    let some (implementedName, fieldNames) := entry.resolved
      | blocked := true
        stillPending := stillPending.push entry
        continue
    let type := entry.type
    -- 本体で override しない命題のフィールドは、deferred で埋める（証明責務になる）。
    -- 一つも override していない型は、ここでは作らず、本体の後で作る（型が後のメンバーを使いうるため）。
    let mut omitted : Array Name := #[]
    let mut ready := !blocked && fieldNames.any declared.contains
    for fieldName in fieldNames do
      unless declared.contains fieldName do
        if !context.plannedOverrides.contains fieldName && (← isPropField implementedName fieldName) then
          omitted := omitted.push fieldName
        else
          ready := false
    -- 先に並べた型を待たずに作るときは、型がエラーなく読めることを確かめる（先の型の instance を使いうるため）。
    if ready && independent && !stillPending.isEmpty then
      ready := (← resolveInContext type).isSome
    if ready then
      let valueName := implementationName implementedName
      -- 先に実装した型クラスの instance を、型の中で使えるようにする（MonoidalCategory が Category を使うなど）。
      let instances := (← get).availableInstances.map (`self ++ ·)
      let type : Term := ⟨← withInstances instances type.raw⟩
      let body ← implementationBody type
        (fieldNames.map fun fieldName => (mkIdent fieldName, omitted.contains fieldName))
        ((← getCurrNamespace) ++ context.structureName.getId ++ valueName)
      pushMethod (mkIdentFrom type valueName) #[] type body (← isPropStructure implementedName)
      modify fun state => { state with
        madeInstances := state.madeInstances.push {
          name := mkIdentFrom entry.type valueName, shown := entry.type
          place := s!"{valueName} の型の override（{", ".intercalate (fieldNames.filter declared.contains |>.map toString).toList}）をすべて書いた"
          before := state.outerMembers.size
          instancesBefore := state.availableInstances
          used := #[type.raw, body.raw] }
        outerMembers := state.outerMembers.push ⟨valueName, .method, #[type.raw, body.raw], type⟩
        availableInstances := state.availableInstances.push valueName }
    else
      blocked := true
      stillPending := stillPending.push entry
  modify fun state => { state with pending := stillPending }

/-- 構造体を宣言する。作れたかどうかを返す。
    フィールドの型が、証明を与えていない証明責務を使うなら、構造体はその証明責務を instance の引数に取る。
    証明責務があるときは、それを使える状態で先に読む。使えない状態で読むと、証明責務をもつ instance が
    解決の候補から外れ、フィールドの型が別の instance で読まれうる。 -/
def declareStructure : ClassM Bool := do
  let context ← read
  let state ← get
  let structureName := context.structureName
  let declaration ← if context.isTrait then `(command|
      class $structureName $(state.classBinders)* where $[$(state.fields):structSimpleBinder]*)
    else `(command|
      structure $structureName $(state.classBinders)* where $[$(state.fields):structSimpleBinder]*)
  if (← pendingObligations).isEmpty then
    elabCommand declaration
  else
    preferWithObligations (withPendingVariables (elabCommand declaration)) (elabCommand declaration)
  return (← getEnv).contains (← structureConstant)

/-- checkFieldsSoFar を行うかを、クラスを読む間だけ、コマンドの scope のオプションに置く名前（内部用）。 -/
def checkFieldsOption : Name := `objectclass.internal.checkFieldsSoFar

/-- 試しに読むとき、ここまでのフィールドで構造体を作れるかを確かめる。作れなければ例外にする。
    構造体の宣言は残さない。 -/
def checkFieldsSoFar : ClassM Unit := do
  let saved ← getThe Command.State
  modifyThe Command.State fun state => { state with messages := {} }
  let ok ← try
      let declared ← declareStructure
      pure (declared && !(← getThe Command.State).messages.hasErrors)
    catch exception =>
      if exception.isInterrupt then throw exception
      pure false
  modifyThe Command.State fun _ => saved
  unless ok do throwError "ここまでのフィールドでは、まだ構造体を作れない"

/-- 構文 start が、直接または間接に self.x の形で使う、このクラスのメンバーの名前。 -/
def usedMembers (members : Array OuterMember) (start : Array Syntax) : NameSet := Id.run do
  let mut pieces := start
  let mut used : NameSet := {}
  let mut changed := true
  while changed do
    changed := false
    for member in members do
      if used.contains member.name then continue
      if pieces.any (refersTo (`self ++ member.name)) then
        used := used.insert member.name
        pieces := pieces ++ member.parts
        changed := true
  return used

/-- let をすべて展開する。 -/
partial def zetaAll (e : Expr) : Expr :=
  e.replace fun sub => match sub with
    | .letE _ _ value body _ => some (zetaAll (body.instantiate1 value))
    | _ => none

def telescopeOf {α : Type} (isLambda : Bool) (e : Expr) (k : Array Expr → Expr → MetaM α) :
    MetaM α :=
  if isLambda then Meta.lambdaTelescope e k else Meta.forallTelescope e k

/-- 補助の定義 outside と、その先頭のメソッドの引数に instance の引数を一つ足して読んだ inside とで、
    値と型が違うかを返す。比べられなければ none を返す。
    let は展開して比べ、使わない instance の引数と、それだけが使うフィールドの違いは見ない。
    dependencies は、それぞれが取るクラスの引数とフィールドの名前である。 -/
def implsDiffer (outside inside : Name) (outsideDependencies insideDependencies : Array Name) :
    CommandElabM (Option Bool) := liftTermElabM do
  let env ← getEnv
  let some outsideInfo := env.find? outside | return none
  let some insideInfo := env.find? inside | return none
  let some outsideValue := outsideInfo.value? | return none
  let some insideValue := insideInfo.value? | return none
  let outsideObligations ← constantObligationArity outside
  let insideObligations ← constantObligationArity inside
  unless outsideObligations == insideObligations do return none
  let leading := outsideObligations
  let compare (isLambda : Bool) (a b : Expr) : MetaM (Option Bool) :=
    telescopeOf isLambda (zetaAll a) fun xs bodyA => telescopeOf isLambda (zetaAll b) fun ys bodyB => do
      let countA := leading + outsideDependencies.size
      let countB := leading + insideDependencies.size
      if xs.size < countA || ys.size < countB + 1 then return none
      let mut sources : Array Expr := (ys.extract 0 leading)
      let mut targets : Array Expr := (xs.extract 0 leading)
      for i in [0:insideDependencies.size] do
        if let some j := outsideDependencies.findIdx? (· == insideDependencies[i]!) then
          sources := sources.push ys[leading + i]!
          targets := targets.push xs[leading + j]!
      let restA := xs.extract countA xs.size
      let restB := ys.extract (countB + 1) ys.size
      if restA.size != restB.size then return some true
      let closedA ← if isLambda then Meta.mkLambdaFVars restA bodyA else Meta.mkForallFVars restA bodyA
      let closedB ← if isLambda then Meta.mkLambdaFVars restB bodyB else Meta.mkForallFVars restB bodyB
      return some (closedA != closedB.replaceFVars sources targets)
  let some valueDiffers ← compare true outsideValue insideValue | return none
  let some typeDiffers ← compare false outsideInfo.type insideInfo.type | return none
  return some (valueDiffers || typeDiffers)

/-- メソッド method の補助の定義を、名前に suffix を付けて作る。作れたら、その名前と、取る引数とフィールドの名前を返す。
    引数とフィールドは、ここまでのメンバーから決め直す。 -/
def elaborateProbe (method : Method) (suffix : String) : ClassM (Option (Name × Array Name)) := do
  let context ← read
  let parts := mkNullNode (method.binders.map (·.raw) ++ #[method.resultType.raw, method.body.raw])
  let impl := (← getCurrNamespace) ++ context.structureName.getId ++
    (method.name.getId.appendAfter suffix) ++ `_impl
  let method := { method with
    impl, dependencies := dependencies context.outers (← currentOuter) parts
    hasImpl := false, reported := false, postponed := false, obligations := 0 }
  modifyThe Command.State fun state => { state with messages := {} }
  let (hasImpl, reported) ← elaborateImpl context.outers context.name.getId (← get).methods method
  if !hasImpl || reported || (← getThe Command.State).messages.hasErrors then return none
  return some (impl, method.dependencies.filterMap fun member =>
    if member.kind == .method then none else some member.name)

/-- 本体で作った instance P : T ごとに、T の instance が P のほかにもあるか（クラスの外の instance か、先に作った
    instance で作れるか）を確かめる。あれば、P より前に読んだメンバーを、P を使える形で読み直し、結果が変わるものを
    エラーにする。書いた順によらずに読むと、P より前に書いたメンバーは外の instance を、後に書いたものは P を使うので、
    その境目で意味が変わることを知らせる。P を作るのに使ったメンバー（override したメンバーとそれが使うもの、
    instance def の本体が使うもの）は、外の instance を使うのが当然なので、読み直さない。
    メソッドは補助の定義の値と型を、フィールドは型を比べる。補助の定義のないメソッド（構造体の後に回すもの）と、
    内部クラスは比べない。 -/
def checkOutsideInstances : ClassM Unit := do
  unless ← reorderEnabled do return
  let tracing ← reorderTracing
  let trace (ref : Syntax) (message : MessageData) : ClassM Unit :=
    if tracing then logInfoAt ref m!"objectclass.reorder: {message}" else pure ()
  let state ← get
  for made in state.madeInstances do
    let shown := toString ((← liftCoreM (PrettyPrinter.ppTerm ⟨made.shown⟩)).pretty 1000)
    let some madeMethod := state.methods.find? (·.name.getId == made.name.getId) | continue
    let instanceType ← forallBinders madeMethod.binders madeMethod.resultType
    let probeBody : Term := ⟨← withInstances (made.instancesBefore.map (`self ++ ·)) (← `(inferInstance))⟩
    let synthesizable ← withRestoring (σ := ClassState) do
      return (← elaborateProbe { madeMethod with body := probeBody } "_outsideInstance").isSome
    unless synthesizable do
      trace made.name m!"{made.name} の型 {shown} の instance は、{made.name} のほかにない"
      continue
    let excluded := usedMembers state.outerMembers made.used
    let candidates := (state.outerMembers.extract 0 made.before).filter fun member =>
      (member.kind == .field || member.kind == .method) && !excluded.contains member.name
    trace made.name m!"{made.name} の型 {shown} の instance は、{made.name} のほかにもある。読み直す：{candidates.map (·.name)}"
    let instanceBinder ← `(bracketedBinder| [$instanceType])
    for member in candidates do
      let base? : Option Method ← if member.kind == .method then
          pure <| (state.methods.find? (·.name.getId == member.name)).filter
            (fun found => found.hasImpl && !found.postponed)
        else do
          let some (fieldName, _) := state.declaredFields.find? (·.1.getId == member.name)
            | pure none
          pure (some {
            name := fieldName, binders := #[], resultType := ← `(_), body := ⟨member.parts[0]!⟩
            impl := .anonymous, dependencies := #[], isLemma := false, hasImpl := false
            reported := false })
      let some base := base? | trace made.name m!"{member.name} は比べられない"; continue
      let differs ← withRestoring (σ := ClassState) do
        let some (outside, outsideDependencies) ← elaborateProbe base "_outside" | return none
        let some (inside, insideDependencies) ←
            elaborateProbe { base with binders := #[instanceBinder] ++ base.binders } "_inside"
          | return none
        implsDiffer outside inside outsideDependencies insideDependencies
      match differs with
      | some true =>
        logErrorAt base.name m!"メンバー {base.name} は、クラスの instance {made.name} より前に読むので、{shown} の instance に、クラスの外の instance を使う（{made.name} を使うと、結果が変わる）。{made.place}後に書けば、クラスの instance を使う。外の instance を使いたいなら、instance を明示する"
      | some false => pure ()
      | none => trace made.name m!"{member.name} は比べられない"

/-- self の型。構造体の証明責務の引数は、推論させる。
    引数は `@x` の形で渡す。型が `∀ {A}, …` の引数を名前だけで渡すと、Lean が `fun {A} => x` に包み、
    内部クラスの型 `c.D` の引数（`@C.x c`）と形が食い違う。証明の引数では、形が違うと一致の判定が
    proof irrelevance で済まされ、`c.D` の値から引数を推論できなくなる。 -/
def selfType : ClassM Term := do
  let context ← read
  let obligations : Array Term :=
    Array.replicate (← constantObligationArity (← structureConstant)) (← `(_))
  let arguments := obligations ++ (← get).selfArguments
  `(@$(context.structureName) $arguments*)

/-- フィールドのないクラス（trait でなく、自身の本体に field も prop もない。内部クラスの中は数えない）か。
    フィールドのないクラスは値をもたないので、構造体を作らず、メソッドと実装は self を取らない。 -/
def isFieldless (isTrait : Bool) (members : Array (TSyntax `member)) : CommandElabM Bool := do
  return !isTrait && (← fieldlessEnabled) && members.all fun member =>
    let raw := member.raw
    raw.isOfKind ``nestedClass || raw.isOfKind ``nestedClassImplements ||
      !(raw[1].isToken "field" || raw[1].isToken "prop")

/-- フィールドのないクラスの、メソッドのクラスの引数の並び。名前のある引数は some、インスタンス引数は none。 -/
def parameterSlots (selfArguments : Array Term) : Array (Option Name) :=
  selfArguments.map fun argument =>
    if argument.raw.isOfKind ``Parser.Term.explicit && argument.raw[1].isIdent then
      some argument.raw[1].getId
    else none

/-- 単独の pre は、読むとエラーを報告する項にする（メンバーの読みは、ほかのエラーと同じに回復する）。 -/
def noValueAt (pre : Name) (node : Syntax) : CommandElabM Syntax := withRef node do
  let message := s!"{pre} は使えない：フィールドのないクラスは値をもたない（メンバーは {pre}.x と書く）"
  return (← `(no_value% $(Syntax.mkStrLit message))).raw

/-- 単独の pre だけを no_value% に替える。内部クラスが外側の値を取る理由にしないため。 -/
partial def withoutLoneValue (pre : Name) (stx : Syntax) : CommandElabM Syntax :=
  match stx with
  | .ident .. => if stx.getId == pre then noValueAt pre stx else pure stx
  | .node info kind arguments => return .node info kind (← arguments.mapM (withoutLoneValue pre))
  | _ => pure stx

/-- 値をもたないクラスの値を通した参照 pre.x を、値を取らない宣言 C.x の適用に読み替える
    （pre は、自身の本体では self、外側の値を引数に取っていた内部クラスでは C.self）。
    - `pre.x.rest` は `(C.x (p := p) …).rest`（クラスの引数を名前で渡し、インスタンス引数と証明責務は推論させる）。
    - `@pre.x` は `(@C.x _ … @p …)`（証明責務とインスタンス引数は `_`）。
    - passParameters なら、クラスの引数 p への `pre.p` は `p` のまま読む（内部クラスは同じ名前の引数で受け取る）。
    - 内部クラスの中（inner）では、引数を innerSelf.p と書く。
    - 単独の pre はエラーにする。 -/
partial def withoutValue (pre structureConstant : Name) (slots : Array (Option Name))
    (passParameters : Bool) (innerSelf : Name) (inner : Bool) (stx : Syntax) : CommandElabM Syntax := do
  let rename (name : Name) : Name := if inner then innerSelf ++ name else name
  let parameters := slots.filterMap id
  let project (head : Term) (tail : Name) : CommandElabM Syntax := do
    let mut result ← `(($head))
    for component in tail.components do
      result ← `($result.$(mkIdent component):ident)
    return result.raw
  let refersPre (node : Syntax) := node.isIdent && pre.isPrefixOf node.getId
  let noValue := noValueAt pre
  let split (node : Syntax) : CommandElabM (Option (Name × Name)) := do
    let rest := node.getId.replacePrefix pre .anonymous
    if passParameters && parameters.contains rest.getRoot then return none
    return some (rest.getRoot, rest.replacePrefix rest.getRoot .anonymous)
  match stx with
  | .ident .. =>
    unless refersPre stx do return stx
    if stx.getId == pre then return ← noValue stx
    let some (member, tail) ← split stx
      | return mkIdentFrom stx (rename (stx.getId.replacePrefix pre .anonymous))
    let head := mkCIdentFrom stx (structureConstant ++ member)
    let named ← parameters.mapM fun parameter =>
      `(Parser.Term.namedArgument| ($(mkIdent parameter):ident := $(mkIdent (rename parameter))))
    let applied : Term := if named.isEmpty then ⟨head⟩
      else ⟨mkNode ``Parser.Term.app #[head, mkNullNode (named.map (·.raw))]⟩
    project applied tail
  | .node info kind arguments =>
    if kind == ``Parser.Term.explicit && refersPre stx[1] then
      if stx[1].getId == pre then return ← noValue stx
      if let some (member, tail) ← split stx[1] then
        let constant := structureConstant ++ member
        let obligations ← constantObligationArity constant
        let mut applied : Array Term := Array.replicate obligations (← `(_))
        for slot in slots do
          applied := applied.push (← match slot with
            | some parameter => `(@$(mkIdent (rename parameter)))
            | none => `(_))
        let head : Term := ⟨mkCIdentFrom stx[1] constant⟩
        return ← project (← if applied.isEmpty then `(@$head) else `(@$head $applied*)) tail
    let inner := inner || kind == ``nestedClass || kind == ``nestedClassImplements
    return .node info kind (← arguments.mapM (withoutValue pre structureConstant slots passParameters innerSelf inner))
  | _ => return stx

@[term_elab noValueTerm] def elabNoValue : Term.TermElab := fun stx _ => do
  match stx with
  | `(no_value% $message:str) => throwError message.getString
  | _ => throwUnsupportedSyntax

/-- 値をもたないクラスなら、自身の本体の self.x を C.x の適用に読み替える。 -/
def withoutSelf (stx : Syntax) : ClassM Syntax := do
  unless (← read).fieldless do return stx
  withoutValue `self (← structureConstant) (parameterSlots (← get).selfArguments) false .anonymous false stx

/-- 構造体の後で、メソッドを並びの順に宣言する。外側の値を引数に取る内部クラスも、並びの位置で宣言する。 -/
def declareMethods (selfType : Term) (selfBinder : TSyntax ``Parser.Term.bracketedBinder) :
    ClassM Unit := do
  let context ← read
  let state ← get
  let outers := context.outers
  let methodParameters := state.methodParameters
  let declareMethod (method : Method) : ClassM Unit := do
    let methodName := mkIdentFrom method.name (context.structureName.getId ++ method.name.getId)
    -- 引数の型でも、外側のメソッドを、補助の定義の適用の let にする。
    let binders : Array (TSyntax ``Parser.Term.bracketedBinder) ← method.binders.mapM fun binder =>
      return ⟨← mapBinderType (fun type => return (← withOuters outers ⟨type⟩).raw) binder.raw⟩
    let binders : Array (TSyntax ``Parser.Term.bracketedBinder) ←
      binders.mapM fun binder => return ⟨← withoutSelf binder.raw⟩
    let type : Term := ⟨← withoutSelf (← withOuters outers method.resultType)⟩
    let body : Term := ⟨← withoutSelf (← withoutExplicitDeferred (← structureConstant)
      (← withOuters outers method.body))⟩
    let selfBinder : Array (TSyntax ``Parser.Term.bracketedBinder) :=
      if context.fieldless then #[] else #[selfBinder]
    -- 内部クラスの型を返すメソッドと、型を省略した override は、戻り値の型を本体から推論する。
    -- lemma は、型があれば theorem にする。
    withRef method.name do
      let parameters := methodParameters.map (·.raw) ++ selfBinder.map (·.raw) ++ binders.map (·.raw)
      let omitted := type.raw.isOfKind ``Parser.Term.hole
      routeDeclaration (hasHole (mkNullNode (parameters ++ #[type.raw, body.raw])) (ellipsis := true))
        (reportLikeImpl method <|
          elaborateThreaded ((← getCurrNamespace) ++ methodName.getId) method.name
            parameters (if omitted then none else some type.raw) body (method.isLemma && !omitted))
        (do
          let command ←
            if omitted then
              `(command| @[reducible] def $methodName:ident
                $methodParameters* $selfBinder* $binders* := $body)
            else if method.isLemma then
              `(command| theorem $methodName:ident
                $methodParameters* $selfBinder* $binders* : $type := $body)
            else
              `(command| @[reducible] def $methodName:ident
                $methodParameters* $selfBinder* $binders* : $type := $body)
          reportLikeImpl method (elabCommand command))
  -- 外側の値を引数に取る内部クラスは、並びの位置（同じ番号のメソッドの直前）に置く。
  -- 構造体の後で決まるメソッドと内部クラスは、まず読んだ位置の instance で宣言する。書いた順によらずに読むときは、
  -- それができなければ、本体でできたすべての instance（自身を除く）を使える形で読み直す。
  let instances := state.availableInstances
  let late (isHere : Nat → Bool) : Array (Syntax × ClassM Unit × Option (ClassM Unit)) :=
    state.lateClasses.filterMap fun (position, declare) =>
      if isHere position then
        some (.missing, declare none selfType, some (declare (some instances) selfType))
      else none
  let mut actions : Array (Syntax × ClassM Unit × Option (ClassM Unit)) := #[]
  for (method, index) in state.methods.zipIdx do
    let retry := if !method.postponed then none else
      (state.rewraps.find? (·.1 == method.name.getId)).map fun (_, wrap) => do
        let (binders, resultType, body) ← wrap (instances.filter (· != method.name.getId))
        declareMethod { method with binders, resultType, body }
    actions := actions ++ late (· == index) |>.push (method.name, declareMethod method, retry)
  -- 最後のメソッドより後のもの。
  actions := actions ++ late (· ≥ state.methods.size)
  -- 読めなかった宣言は保留にし、ほかの宣言ができるたびに読み直す。
  elaborateReordering (σ := ClassState) actions (ref := (·.1)) fun unread (_, declare, retry) => do
    match unread, retry with
    | some _, some retry => unless ← attemptRestoring (σ := ClassState) declare do retry
    | _, _ => declare

/-- implements の型ごとに、名前が一致する override から値 C.toX を作る。型クラスなら instance にする。
    implements の型と、その型クラスの名前の組を返す。 -/
def declareImplementations (selfBinder : TSyntax ``Parser.Term.bracketedBinder) :
    ClassM (Array (Term × Name)) := do
  let context ← read
  let state ← get
  let outers := context.outers
  let structureName := context.structureName
  let methodParameters := state.methodParameters
  let overrides := state.overrides
  let namespaceName ← getCurrNamespace
  -- 先に並べた型の値 self.toX のうち、もう宣言したもの。
  let declared (priorInstances : Array Name) : ClassM (Array Name) := do
    let env ← getEnv
    return priorInstances.filter fun instanceName =>
      env.contains (namespaceName ++ structureName.getId ++ instanceName.replacePrefix `self .anonymous)
  -- 型を読み、実装する構造体の名前とフィールドの名前を返す。先に並べた型の値を、instance として使う。
  -- 本体の instance def も使える（本体の後で作る実装は、どの instance def よりも後にできる）。
  let instanceMethods := state.instanceMethods.map (`self ++ ·.getId)
  let selfBinder : Array (TSyntax ``Parser.Term.bracketedBinder) :=
    if context.fieldless then #[] else #[selfBinder]
  let read (priorInstances : Array Name) (type : Term) : ClassM (Term × Term × Name × Array Name) := do
    let type : Term := ⟨← withInstances (← declared (instanceMethods ++ priorInstances)) type.raw⟩
    let typeTerm : Term := ⟨← withoutSelf (← withOuters outers type)⟩
    -- 型が、証明責務をもつ instance を使うことがある（法則を省いた圏の上の関手など）。
    let pending ← pendingObligations
    let (implementedName, fieldNames) ← liftTermElabM do
      withObligations pending.toList fun _ =>
      Term.elabBinders (methodParameters.map (·.raw) ++ selfBinder.map (·.raw)) fun _ => do
        let t ← Term.withoutErrToSorry (Term.elabType typeTerm)
        let t ← Meta.whnfR (← instantiateMVars t)
        let env ← getEnv
        match t.getAppFn.constName? with
        | some implementedName =>
          unless isStructure env implementedName do
            throwErrorAt type "'{type}' in implements is not a structure"
          return (implementedName,
            getStructureFieldsFlattened env implementedName (includeSubobjectFields := false))
        | none => throwErrorAt type "'{type}' in implements is not a structure"
    return (type, typeTerm, implementedName, fieldNames)
  -- override したメンバーと型のフィールドの対応を調べる。
  let checkOverrides (fieldNamesOf : Array (Array Name)) : ClassM Unit := do
    let mut assigned : Array Name := #[]
    for fieldNames in fieldNamesOf do
      for member in overrides.filter fun member => fieldNames.contains member.getId do
        if assigned.contains member.getId then
          throwErrorAt member "'{member}' is a field of more than one class in implements"
        assigned := assigned.push member.getId
    for member in overrides do
      unless assigned.contains member.getId do
        throwErrorAt member "'{member}' is not a field of any class in implements"
  -- 対応の誤りは、値を作る前に報告する。後の型が、これから作る前の型の値を使うときは、
  -- ここではまだ読めないので、値を作った後で調べる。
  let early ← (try
      let mut priorInstances : Array Name := #[]
      let mut fieldNamesOf : Array (Array Name) := #[]
      for type in context.header do
        let (_, _, implementedName, fieldNames) ← read priorInstances type
        fieldNamesOf := fieldNamesOf.push fieldNames
        priorInstances := priorInstances.push (`self ++ implementationName implementedName)
      pure (some fieldNamesOf)
    catch _ => pure none)
  if let some fieldNamesOf := early then checkOverrides fieldNamesOf
  -- 型を並びの順に読み、値を作る。後の型は、先に並べた型の値 self.toX を instance として使える。
  let mut implemented : Array (Term × Name) := #[]
  let mut fieldNamesOf : Array (Array Name) := #[]
  let mut priorInstances : Array Name := #[]
  for headerType in context.header do
    let (type, typeTerm, implementedName, fieldNames) ← read priorInstances headerType
    let own := overrides.filter fun member => fieldNames.contains member.getId
    -- override しない命題のフィールドは deferred で埋める。データのフィールドは Lean の既定値に任せる。
    let mut omitted : Array Name := #[]
    for fieldName in fieldNames do
      unless own.any (·.getId == fieldName) do
        if ← isPropField implementedName fieldName then
          omitted := omitted.push fieldName
    let valueName := mkIdentFrom type (structureName.getId ++ implementationName implementedName)
    withRef type do
      -- 本体の途中でメソッドとして作った値は、もう宣言してある。
      unless state.availableInstances.contains (implementationName implementedName) &&
          !state.instanceMethods.any (·.getId == implementationName implementedName) do
        let entries := own.map (·, false) ++ omitted.map fun fieldName => (mkIdentFrom type fieldName, true)
        let body : Term := ⟨← withoutSelf (← withoutExplicitDeferred (← structureConstant)
          (← withOuters outers
            (← implementationBody type entries ((← getCurrNamespace) ++ valueName.getId))))⟩
        let parameters := methodParameters.map (·.raw) ++ selfBinder.map (·.raw)
        let isProposition ← isPropStructure implementedName
        routeDeclaration (hasHole body)
          (elaborateThreaded ((← getCurrNamespace) ++ valueName.getId) type
            parameters typeTerm body isProposition)
          (do
            if isProposition then
              elabCommand (← `(command| theorem $valueName:ident $methodParameters*
                $selfBinder* : $typeTerm := $body))
            else
              elabCommand (← `(command| @[reducible] def $valueName:ident $methodParameters*
                $selfBinder* : $typeTerm := $body)))
      if isClass (← getEnv) implementedName then
        -- Lean は、型にも他のインスタンス引数にも現れず推論できない引数 self を持つ instance を登録しない。
        -- 実装する型が self を含まないとき（例: `Inhabited Nat`）は、値 C.toX だけを作る。
        -- 証明責務をもつ値も instance にする。証明責務は instance の引数なので、証明を与えた後か、
        -- 証明責務を引数にする宣言の中で、解決できる。
        let valueConstant := (← getCurrNamespace) ++ valueName.getId
        if (← getEnv).contains valueConstant then
          -- trait の実装は、self が instance の引数なので上の検査を通るが、trait の引数が実装する型から
          -- 決まらないと、Lean は解決の順序を決められず、登録を断る。そのときも、値 C.toX だけを作る。
          liftTermElabM do
            try
              Meta.checkImpossibleInstance (← getConstInfo valueConstant)
              Meta.addInstance valueConstant .global (eval_prio default)
            catch _ => pure ()
    implemented := implemented.push (headerType, implementedName)
    fieldNamesOf := fieldNamesOf.push fieldNames
    priorInstances := priorInstances.push (`self ++ implementationName implementedName)
  if early.isNone then checkOverrides fieldNamesOf
  return implemented

/-- instance def で宣言したメソッドの型が型クラスであることを確かめ、クラスの外向けに instance として登録する。
    登録は、すべてのメンバーを宣言した後にする（位置より前のメンバーが instance を拾わないようにする）。 -/
def registerInstanceMethods : ClassM Unit := do
  let structureConstant ← structureConstant
  for method in (← get).instanceMethods do
    let constant := structureConstant ++ method.getId
    -- 宣言に失敗したメソッドは、そのエラーだけを報告する。
    unless (← getEnv).contains constant do continue
    let isClassType ← liftTermElabM do
      Meta.forallTelescopeReducing (← getConstInfo constant).type fun _ body =>
        return (← Meta.isClass? body).isSome
    unless isClassType do
      throwErrorAt method m!"instance def {method} の型は、型クラスでなければならない"
    -- 実装 toX と同じく、Lean が instance として登録できないとき（self が型から決まらないとき）は、値だけを作る。
    liftTermElabM do
      try
        Meta.checkImpossibleInstance (← getConstInfo constant)
        Meta.addInstance constant .global (eval_prio default)
      catch _ => pure ()

/-- prop と lemma の使い分けと、private なメンバーの参照を調べる。 -/
def checkMembers (implemented : Array (Term × Name)) : ClassM Unit := do
  let context ← read
  let state ← get
  let namespaceName := context.namespaceName
  let structureConstant ← structureConstant
  -- 型が命題であるメンバーは prop と lemma、そうでないメンバーは field と def で宣言する。
  for (fieldName, _, isProposition) in state.declaredFields do
    checkProposition (structureConstant ++ fieldName.getId) fieldName isProposition "field" "prop"
  for (method, isLemma) in state.declaredMethods do
    checkProposition (structureConstant ++ method.getId) method isLemma "def" "lemma"
  for (constant, functionName, isLemma) in state.staticDefs do
    checkProposition constant functionName isLemma "static def" "static lemma"
  -- private なメンバーを記録してから、このクラスの宣言が使う private なメンバーを調べる。
  for (fieldName, isPrivate, _) in state.declaredFields do
    if isPrivate then
      modifyEnv (privateMemberExt.addEntry · (structureConstant ++ fieldName.getId, namespaceName))
  for method in state.privateMethods do
    modifyEnv (privateMemberExt.addEntry · (structureConstant ++ method, namespaceName))
    modifyEnv (privateMemberExt.addEntry · (structureConstant ++ method ++ `_impl, namespaceName))
  for (fieldName, _, _) in state.declaredFields do
    checkPrivateUse namespaceName (structureConstant ++ fieldName.getId) fieldName
  for method in state.methods do
    checkPrivateUse namespaceName (structureConstant ++ method.name.getId) method.name
  for (constant, functionName, _) in state.staticDefs do
    checkPrivateUse namespaceName constant functionName
  for (type, implementedName) in implemented do
    checkPrivateUse namespaceName (structureConstant ++ implementationName implementedName) type

/-- private を付けた内部クラスの宣言と、外側のクラスのメソッド D を、このクラスの private とする。 -/
def registerPrivateClass (nestedName qualifiedName : Ident) : ClassM Unit := do
  let context ← read
  if context.privateClasses.contains qualifiedName.getId then
    let currentNamespace ← getCurrNamespace
    for head in [context.namespaceName ++ nestedName.getId,
        currentNamespace ++ context.structureName.getId ++ nestedName.getId] do
      modifyEnv (privateClassExt.addEntry · (head, context.namespaceName))

mutual

/-- 外側の値を引数に取る内部クラス D を登録する。
    D が、証明を後回しにした外側のメソッドか、外側の値そのものを使うとき、D は外側のフィールドの値を
    取り込めない（そのメソッドは、外側の構造体の後で宣言する）。そこで D の構造体 C.D.Class は、
    C の引数（暗黙）と C の値 «C.self» を引数に取り、C の構造体の後で宣言する。
    C.D は、その型を返すメソッドにする。型は、取り込む内部クラスと同じく self.D と書ける。 -/
partial def addValueClass (nestedName qualifiedName : Ident)
    (nestedParameters : Array (TSyntax `classParameter)) (nestedHeader : Array Term)
    (nestedMembers : Array (TSyntax `member)) (isTrait : Bool)
    (rewrap : Array Name → CommandElabM NestedParts) : ClassM Unit := do
  let context ← read
  let state ← get
  let value := Name.mkSimple (toString context.selfName)
  let parameterNames := state.outerMembers.filterMap fun member =>
    if member.kind == .parameter then some member.name else none
  -- 値をもたない外側のクラスでは、D は外側の値を取らず、C.self.x を C.x の適用として読む。
  let fieldless := context.fieldless
  let outerConstant ← structureConstant
  let slots := parameterSlots state.selfArguments
  let read (stx : Syntax) : CommandElabM Syntax :=
    if fieldless then
      withoutValue context.selfName outerConstant slots true (nestedName.getId ++ `self) false stx
    else
      pure (readOuterByValue context.selfName value (nestedName.getId ++ `self) parameterNames false stx)
  let readParts (parts : NestedParts) : CommandElabM NestedParts :=
    return (← parts.1.mapM fun x => return ⟨← read x.raw⟩, ← parts.2.1.mapM fun x => return ⟨← read x.raw⟩,
      ← parts.2.2.mapM fun x => return ⟨← read x.raw⟩)
  let original := (nestedParameters, nestedHeader, nestedMembers)
  -- フィールドのない内部クラスは、型を作らないので、外側に型を返すメソッド D を置かない。
  let nestedFieldless ← isFieldless isTrait nestedMembers
  let nestedStructureName := if nestedFieldless then qualifiedName
    else mkIdentFrom nestedName (qualifiedName.getId ++ `Class)
  let methodParameters := state.methodParameters
  let outers := context.outers
  let privateClasses := context.privateClasses
  -- C の外側のクラスから D が使う値は、C も取り込んでいるので、C の引数として受け取る。
  -- instances を与えれば、外側のその instance を使える形で読み直す。
  let declare (instances : Option (Array Name)) (selfType : Term) : CommandElabM Unit := do
    let (nestedParameters, nestedHeader, nestedMembers) ← match instances with
      | some instances => readParts (← rewrap instances)
      | none => readParts original
    let mut parameters : Array (TSyntax `classParameter) := #[]
    for binder in methodParameters do
      match binder with
      | `(bracketedBinder| {$parameterName:ident : $type}) =>
        parameters := parameters.push (← `(classParameter| {$parameterName:ident : $type}))
      | `(bracketedBinder| [$type]) =>
        parameters := parameters.push (← `(classParameter| [$type]))
      | _ => throwUnsupportedSyntax
    unless fieldless do
      parameters := parameters.push (← `(classParameter| ($(mkIdent value):ident : $selfType)))
    elaborateClass qualifiedName nestedStructureName outers (parameters ++ nestedParameters)
      nestedHeader nestedMembers privateClasses isTrait
  registerPrivateClass nestedName qualifiedName
  if nestedFieldless then
    modify fun state => { state with
      lateClasses := state.lateClasses.push (state.methods.size, declare)
      valueClasses := state.valueClasses.push nestedName.getId }
    return
  let type ← `(_)
  let namedApplication (valueOf : Name → Name) : CommandElabM Term := do
    let named ← (slots.filterMap id).mapM fun parameter =>
      `(Parser.Term.namedArgument| ($(mkIdent parameter):ident := $(mkIdent (valueOf parameter))))
    if named.isEmpty then return nestedStructureName
    `(($(⟨mkNode ``Parser.Term.app #[nestedStructureName, mkNullNode (named.map (·.raw))]⟩)))
  let body ← if fieldless then namedApplication id
    else `(($nestedStructureName $(mkIdent `self)))
  let siblingBody ← if fieldless then namedApplication (context.selfName ++ ·)
    else `(($nestedStructureName $(mkIdent context.selfName)))
  -- メソッド D は self そのものを使うので、補助の定義を作らない。D を使うメソッドも、構造体の後で宣言する。
  let accessor : Method := {
    name := nestedName, binders := #[], resultType := type, body
    impl := (← getCurrNamespace) ++ context.structureName.getId ++ nestedName.getId ++ `_impl
    dependencies := #[], isLemma := false, hasImpl := false, reported := false, postponed := true }
  modify fun state => { state with
    lateClasses := state.lateClasses.push (state.methods.size, declare)
    methods := state.methods.push accessor
    valueClasses := state.valueClasses.push nestedName.getId
    outerMembers := state.outerMembers.push ⟨nestedName.getId, .method, #[body], type⟩
    methodApplications := state.methodApplications.push
      (nestedName.getId, mkIdent (`self ++ nestedName.getId))
    siblingApplications := state.siblingApplications.push (nestedName.getId, siblingBody) }

/-- 内部クラスを展開する。外側の先行メンバーへの参照は、内部クラスの引数として取り込む。
    取り込みがあるとき、構造体は C.D.Class とし、C.D はその型を返すメソッドにする。 -/
partial def elaborateNestedClass (nestedName : Ident)
    (nestedParameters : Array (TSyntax `classParameter)) (nestedHeader : Array Term)
    (nestedMembers : Array (TSyntax `member)) (isTrait : Bool) : ClassM Unit := do
  let context ← read
  let state ← get
  let name := context.name
  let qualifiedName := mkIdentFrom nestedName (name.getId ++ nestedName.getId)
  let siblingApplications := state.siblingApplications
  let nestedParameters : Array (TSyntax `classParameter) :=
    nestedParameters.map (⟨applyNested siblingApplications ·.raw⟩)
  let nestedHeader : Array Term := nestedHeader.map (⟨applyNested siblingApplications ·.raw⟩)
  let nestedMembers : Array (TSyntax `member) :=
    nestedMembers.map (⟨applyNested siblingApplications ·.raw⟩)
  -- 値をもたない外側のクラスの単独の C.self は、エラーにする項に替える（外側の値を取る理由にしない）。
  let lone (stx : Syntax) : CommandElabM Syntax :=
    if context.fieldless then withoutLoneValue context.selfName stx else pure stx
  let nestedParameters ← nestedParameters.mapM fun x => return (⟨← lone x.raw⟩ : TSyntax `classParameter)
  let nestedHeader ← nestedHeader.mapM fun x => return (⟨← lone x.raw⟩ : Term)
  let nestedMembers ← nestedMembers.mapM fun x => return (⟨← lone x.raw⟩ : TSyntax `member)
  -- 外側の値 C.self.toX を、内部クラスの中で instance として使えるようにする。引数の型でも使える。
  let selfName := context.selfName
  let wrapNested (instances : Array Name) : CommandElabM NestedParts := do
    let outerInstances := instances.map (selfName ++ ·)
    let mut wrappedParameters : Array (TSyntax `classParameter) := #[]
    for parameter in nestedParameters do
      let index := if parameter.raw[1].isIdent then 3 else 1
      wrappedParameters := wrappedParameters.push
        ⟨parameter.raw.setArg index (← withInstances outerInstances parameter.raw[index])⟩
    let mut wrappedHeader : Array Term := #[]
    for type in nestedHeader do
      wrappedHeader := wrappedHeader.push ⟨← withInstances outerInstances type.raw⟩
    let mut wrappedMembers : Array (TSyntax `member) := #[]
    for nestedMember in nestedMembers do
      wrappedMembers := wrappedMembers.push ⟨← memberWithInstances outerInstances nestedMember.raw⟩
    return (wrappedParameters, wrappedHeader, wrappedMembers)
  let (nestedParameters, nestedHeader, nestedMembers) ← wrapNested state.availableInstances
  let nestedOuters := context.outers.push (← currentOuter)
  let nestedSyntax := mkNullNode
    (nestedParameters.map (·.raw) ++ nestedHeader.map (·.raw) ++ nestedMembers.map (·.raw))
  checkImplementationUse context.selfName nestedSyntax
  checkOuterReferences nestedOuters nestedSyntax
  -- 証明を後回しにした外側のメソッドか、外側の値そのものを使う内部クラスは、外側の値を引数に取る。
  -- 法則を省いた外側の実装 C.self.toX は、内部クラスがどれも instance として使いうるので、
  -- その後の内部クラスはすべて、外側の値を引数に取る。
  -- 外側のクラス自身か、それを使う外側の static def を使う内部クラスも、外側の構造体の後で宣言する。
  let usesValue := state.methods.any (fun method =>
      method.postponed && refersTo (context.selfName ++ method.name.getId) nestedSyntax) ||
    (nestedSyntax.find? fun node => node.isIdent && node.getId == context.selfName).isSome ||
    namesClass name.getId nestedSyntax || refersToStatic name.getId state.lateStatics nestedSyntax
  if usesValue then
    addValueClass nestedName qualifiedName nestedParameters nestedHeader nestedMembers isTrait wrapNested
    return
  let captured := captures nestedOuters qualifiedName.getId nestedSyntax
  let capturedParameters ← captured.mapM fun (_, member) =>
    if member.kind == .instance then `(classParameter| [$(member.type)])
    else `(classParameter| ($(mkIdent member.name) : $(member.type)))
  -- インスタンス引数は、構造体に適用するとき推論させる。
  let explicitCaptured := captured.filter (·.2.kind != .instance)
  -- フィールドのない内部クラスは、型を作らないので、外側に型を返すメソッド D を置かない。
  if ← isFieldless isTrait nestedMembers then
    elaborateClass qualifiedName qualifiedName nestedOuters
      (capturedParameters ++ nestedParameters) nestedHeader nestedMembers context.privateClasses isTrait
    registerPrivateClass nestedName qualifiedName
    return
  let nestedStructureName := if captured.isEmpty then qualifiedName
    else mkIdentFrom nestedName (qualifiedName.getId ++ `Class)
  elaborateClass qualifiedName nestedStructureName nestedOuters
    (capturedParameters ++ nestedParameters) nestedHeader nestedMembers context.privateClasses isTrait
  registerPrivateClass nestedName qualifiedName
  unless captured.isEmpty do
    -- この本体では、自身のフィールドを self.x、引数と取り込んだ値を x で渡す。
    -- 値は、暗黙の引数を補わずに渡す。
    let arguments : Array Term ← explicitCaptured.mapM fun (outer, member) =>
      if outer.name == name.getId && member.kind == .field then `(@$(mkIdent (`self ++ member.name)))
      else `(@$(mkIdent member.name))
    -- 後続の内部クラスでは C.self.x で渡し、その内部クラスにも取り込ませる。
    let siblingArguments : Array Term ← explicitCaptured.mapM fun (outer, member) =>
      `(@$(mkIdent (outer.selfName ++ member.name)))
    let type ← `(_)
    let body ← `(($nestedStructureName $arguments*))
    let siblingBody ← `(($nestedStructureName $siblingArguments*))
    pushMethod nestedName #[] type body
    modify fun state => { state with
      outerMembers := state.outerMembers.push ⟨nestedName.getId, .method, #[body], type⟩
      fieldApplications := state.fieldApplications.push (nestedName.getId, body)
      methodApplications := state.methodApplications.push
        (nestedName.getId, mkIdent (`self ++ nestedName.getId))
      siblingApplications := state.siblingApplications.push (nestedName.getId, siblingBody) }

/-- メンバーを一つ読む。 -/
partial def elaborateMember (member : TSyntax `member) : ClassM Unit := do
  -- 内部クラスの子は、class か trait、名前、引数、[implements、ヘッダー、]「:」、メンバーの順に並ぶ。
  let raw := member.raw
  if raw.isOfKind ``nestedClass || raw.isOfKind ``nestedClassImplements then
    let hasHeader := raw.isOfKind ``nestedClassImplements
    let nestedHeader : Array Term :=
      if hasHeader then (raw[4].getArgs.filter (!·.isAtom)).map (⟨·⟩) else #[]
    elaborateNestedClass ⟨raw[1]⟩ (raw[2].getArgs.map (⟨·⟩)) nestedHeader
      (raw[if hasHeader then 6 else 4].getArgs.map (⟨·⟩)) (isTraitKeyword raw[0])
    return
  match member with
  | `(member| $modifiers:memberModifier* static def $functionName:ident
      $binders:bracketedBinder* : $type:term := $body:term) =>
    declareStaticDef modifiers functionName binders type body
  | `(member| $modifiers:memberModifier* field $fieldName:ident $[: $declaredType:term]?) =>
    addField modifiers fieldName declaredType
  | `(member| $modifiers:memberModifier* def $method:ident $binders:bracketedBinder*
      $[: $declaredType:term]? := $body:term) =>
    addMethodMember modifiers method binders declaredType body
  | _ => throwUnsupportedSyntax

/-- メンバーを読む。メンバーを一つ読むたびに、フィールドがそろった implements の型の値 toX を作る。
    書いた順によらずに読むときは、読めなかったメンバーを保留にし、ほかのメンバーが読めるたびに読み直す
    （`elaborateReordering`）。試しに読むときは、次も確かめる。
    - まだ読んでいないメンバーを、self.x か裸の名前で指さないか。
    - フィールドなら、ここまでのフィールドで構造体を作れるか。
    値 toX はメンバーとは別に試し、作れなければ、次にメンバーが読めたときに試し直す。 -/
partial def readMembers (members : Array (TSyntax `member)) : ClassM Unit := do
  -- 試しに作るとき、補助の定義を作れなかった値 toX（構造体の後に回すものを除く）は、作れなかったものとする。
  -- 補助の定義は、メソッドの構文の外のエラー（まだない instance など）では、エラーを出さずに作らないため。
  let checkImpls (before : Nat) : ClassM Unit := do
    for method in (← get).methods.extract before do
      unless method.postponed || method.hasImpl || method.reported do
        throwError m!"メソッド {method.name} の補助の定義を、まだ作れない"
  let run (unread : Option NameSet) (member : TSyntax `member) : ClassM Unit := do
    let raw := member.raw
    if let some unread := unread then
      -- まだ読んでいないメンバーを self.x か裸の名前で指すメンバーは、待つ（autoImplicit などで読めてしまうことがあるため）。
      if let some name := laterNameIn unread raw then
        throwError m!"まだ読んでいないメンバー {name} を指す"
    elaborateMember member
    if raw.isOfKind ``nestedClass || raw.isOfKind ``nestedClassImplements then return
    match unread with
    | some _ =>
      if raw[1].isToken "field" && (← getOptions).getBool checkFieldsOption true then checkFieldsSoFar
      let made := (← get).methods.size
      discard <| attemptRestoring (σ := ClassState) do completeImplementations; checkImpls made
    | none => completeImplementations
  -- 進まなくなったとき、保留のメンバーが互いを指しあっていれば、循環として知らせる。
  let stuck (waiting : Array (TSyntax `member)) : ClassM Unit := do
    let cycle := findCycle (waiting.map (·.raw))
    if cycle.isEmpty then return
    let some first := waiting.find? fun member => (memberDeclaredNames member.raw).contains cycle[0]!
      | return
    let path := MessageData.joinSep (cycle.toList.map fun name => m!"{name}") " → "
    logErrorAt first m!"メンバーが互いを待っていて、どの順でも読めない（{path}）。輪のどれかを、ほかを使わずに書く"
  elaborateReordering (σ := ClassState) members run (names := (memberDeclaredNames ·.raw)) (ref := (·.raw))
    (stuck := stuck)
    -- 最後に、作れる値 toX を作る。補助の定義を作れなくても、書いた順に読むときと同じに作り、そのエラーを報告する。
    (finish := do
      let made := (← get).methods.size
      let made ← attemptRestoring (σ := ClassState) (do completeImplementations; checkImpls made)
      unless made do completeImplementations)

/-- name はクラスの名前、structureName は生成する構造体の名前である。
    static def と内部クラスは name の名前空間に、フィールドとメソッドは structureName の名前空間に置く。 -/
partial def elaborateClass (name structureName : Ident) (outers : Array Outer)
    (parameters : Array (TSyntax `classParameter))
    (header : Array Term)
    (members : Array (TSyntax `member)) (privateClasses : NameSet) (isTrait : Bool := false) :
    CommandElabM Unit := do
  -- 内部クラスからも、外側のクラスで先に定義した static def を参照できる。
  let namespaceName := (← getCurrNamespace) ++ name.getId
  modifyEnv (·.registerNamespace namespaceName)
  withScope (fun scope =>
      { scope with openDecls := .simple namespaceName [] :: scope.openDecls }) do
    let plannedOverrides : Array Name := members.filterMap fun member =>
      if member.raw[0].getArgs.any (·[0].isToken "override") && member.raw[2].isIdent then
        some member.raw[2].getId
      else none
    -- implements の型。名前で書いた型は、ここでフィールドの名前が分かる。ほかの型は、先行メンバーの下で読めた
    -- ときに分かる。フィールドをすべて override したら、値 toX を作る。
    let mut pending : Array PendingImplementation := #[]
    for type in header do
      pending := pending.push {
        type, written := ← writtenImplementationName? type, resolved := ← resolveImplemented? type }
    let fieldless ← isFieldless isTrait members
    let context : ClassContext := {
      name, structureName, outers, header, privateClasses, namespaceName, plannedOverrides, isTrait
      fieldless, selfName := name.getId.componentsRev.head! ++ `self }
    let stages : ClassM Unit := do
      parameters.forM addParameter
      readMembers members
      checkOutsideInstances
      -- 構造体を作れなかったときは、そのエラーだけを報告する。
      -- フィールドのないクラスは、構造体を作らない。
      unless context.fieldless do
        unless ← declareStructure do
          return
      let selfType ← selfType
      let selfBinder ← if isTrait then `(bracketedBinder| [$(mkIdentFrom name `self):ident : $selfType])
        else `(bracketedBinder| ($(mkIdentFrom name `self):ident : $selfType))
      declareMethods selfType selfBinder
      let implemented ← declareImplementations selfBinder
      registerInstanceMethods
      checkMembers implemented
    (stages.run context).run' { pending }

end

/-- prop と lemma を直し、省略した self. を補ってから、クラスを展開する（一度読む）。 -/
def elaborateTopClassOnce (name : Ident) (parameters : Array (TSyntax `classParameter))
    (header : Array Term) (members : Array (TSyntax `member)) (isTrait : Bool) :
    CommandElabM Unit := do
  let members ← members.mapM fun member => withoutPropositionKeywords member.raw
  let (members, privateClasses) := withoutPrivateClasses name.getId members
  -- 証明の穴に、別のモジュールで保存した fill の証明を差し込む。
  let classPath := (← getCurrNamespace) ++ name.getId
  modifyEnv (memberNamesExt.setState · (← classMemberNames (header.map (·.raw)) members))
  let errorCount := fun (log : MessageLog) => (log.toList.filter (·.severity == .error)).length
  let errorsBefore := errorCount (← get).messages
  let members ← spliceMembers classPath false members
  let (parameters, header, members) ← resolveClass #[] (name.getId.componentsRev.head! ++ `self)
    (parameters.map (·.raw)) (header.map (·.raw)) members
  elaborateClass name name #[] (parameters.map (⟨·⟩)) (header.map (⟨·⟩)) (members.map (⟨·⟩))
    privateClasses isTrait
  -- クラスにエラーがあれば、使われなかった fill は報告しない（エラーで使う前に止まりうるため）。
  if errorCount (← get).messages == errorsBefore then
    checkUnusedFills classPath name

/-- クラスを展開する。書いた順によらずに読むときは、まず、フィールドを試すたびにそこまでのフィールドで
    構造体を作ってみること（checkFieldsSoFar。フィールドの数の二乗の時間がかかる）をせずに読む。
    エラーが一つでも出たら、すべてを戻し、確かめながら読み直す。エラーは、読み直したときのものだけを報告する。 -/
def elaborateTopClass (name : Ident) (parameters : Array (TSyntax `classParameter))
    (header : Array Term) (members : Array (TSyntax `member)) (isTrait : Bool := false) :
    CommandElabM Unit := do
  let read (checkFields : Bool) : CommandElabM Unit :=
    withScope (fun scope => { scope with opts := scope.opts.setBool checkFieldsOption checkFields })
      (elaborateTopClassOnce name parameters header members isTrait)
  unless ← reorderEnabled do return ← read true
  let fast ← (attemptRestoring (σ := Unit) (liftM (read false) : StateT Unit CommandElabM Unit)).run' ()
  unless fast do read true

elab_rules : command
  | `(command| trait $name:ident $parameters:classParameter* : $members:member*) =>
    elaborateTopClass name parameters #[] members (isTrait := true)
  | `(command| trait $name:ident $parameters:classParameter* implements $header:term,* : $members:member*) =>
    elaborateTopClass name parameters header.getElems members (isTrait := true)
  | `(command| class $name:ident $parameters:classParameter* : $members:member*) =>
    elaborateTopClass name parameters #[] members
  | `(command| class $name:ident $parameters:classParameter* implements $header:term,* : $members:member*) =>
    elaborateTopClass name parameters header.getElems members

end ObjectClass
