import ObjectClass.Implements
import ObjectClass.Order

open Lean Elab Command Parser.Command

namespace ObjectClass

/-! 展開の前処理：省略した self. の補い、private な内部クラス、prop と lemma の読み替え。 -/

/-- 型の中で束縛される変数の名前。省略した self. を補うとき、これらの名前は置き換えない。 -/
partial def boundNames (stx : Syntax) : Array Name :=
  let binders : Array Syntax :=
    if stx.isOfKind ``Lean.binderIdent then #[stx[0]]
    else if stx.isOfKind ``Parser.Term.explicitBinder || stx.isOfKind ``Parser.Term.implicitBinder ||
        stx.isOfKind ``Parser.Term.strictImplicitBinder || stx.isOfKind ``Parser.Term.forall then
      stx[1].getArgs
    else if stx.isOfKind ``Parser.Term.basicFun then
      stx[0].getArgs.map fun binder =>
        if binder.isOfKind ``Parser.Term.typeAscription then binder[1] else binder
    else #[]
  stx.getArgs.foldl (· ++ boundNames ·) ((binders.filter (·.isIdent)).map (·.getId))

/-- メンバーが宣言する名前（field、def、static def、内部クラスの名前）。 -/
def memberDeclaredNames (member : Syntax) : Array Name :=
  if member.isOfKind ``nestedClass || member.isOfKind ``nestedClassImplements then #[member[1].getId]
  else if member[1].isToken "static" then #[member[3].getId]
  else if member[2].isIdent then #[member[2].getId]
  else #[]

/-- 構文 stx の中で、メンバーを指しうる名前。self.x の x と、局所束縛でない裸の名前の先頭の部分。
    射影 e.x のフィールド名、名前付き引数 (x := e) と構造体の値 { x := e } のフィールド名は除く。 -/
partial def memberNameRoots (bound : Array Name) (stx : Syntax) : Array Name :=
  if stx.isIdent then
    let components := stx.getId.components
    if components.head? == some `self then
      match components with
      | _ :: name :: _ => #[name]
      | _ => #[]
    else if !bound.contains stx.getId.getRoot then #[stx.getId.getRoot]
    else #[]
  else if stx.isOfKind ``Parser.Term.proj then memberNameRoots bound stx[0]
  else if stx.isOfKind ``Parser.Term.namedArgument then memberNameRoots bound stx[3]
  else if stx.isOfKind ``Parser.Term.structInstLVal then #[]
  else stx.getArgs.flatMap (memberNameRoots bound)

/-- 内部クラス member の中で宣言する名前（引数とメンバー。内部クラスの中の内部クラスも含む）。 -/
partial def nestedDeclaredNames (member : Syntax) : Array Name :=
  let membersIndex := if member.isOfKind ``nestedClassImplements then 6 else 4
  let parameters := member[2].getArgs.filterMap fun parameter =>
    if parameter[1].isIdent then some parameter[1].getId else none
  member[membersIndex].getArgs.foldl (fun names inner =>
    let names := names ++ memberDeclaredNames inner
    if inner.isOfKind ``nestedClass || inner.isOfKind ``nestedClassImplements then
      names ++ nestedDeclaredNames inner
    else names) parameters

/-- メンバー member の引数、型、本体が指しうるメンバーの名前（self.x の x と、裸の名前）。
    内部クラスは、裸の名前だけを、内部で宣言する名前を除いて数える（外側の self.x は、内部クラスを読むときに調べる）。 -/
def memberReferences (member : Syntax) : Array Name :=
  if member.isOfKind ``nestedClass || member.isOfKind ``nestedClassImplements then
    let inner := nestedDeclaredNames member
    let parts := mkNullNode (member.getArgs.extract 2 member.getNumArgs)
    (memberNameRoots (boundNames parts ++ inner) parts).filter (!inner.contains ·)
  else
    -- 宣言の名前より後の部分（引数、型、本体）。
    let start := if member[1].isToken "static" then 4 else 3
    let parts := mkNullNode (member.getArgs.extract start member.getNumArgs)
    memberNameRoots (boundNames parts) parts

/-- メンバー member が指す、まだ読んでいないメンバーの名前 unread のうち最初のもの。 -/
def laterNameIn (unread : NameSet) (member : Syntax) : Option Name :=
  (memberReferences member).find? unread.contains

/-- 互いを指しあう（循環する）メンバーの並び。members のうち、名前で指しあう輪を一つ探す。なければ空。 -/
partial def findCycle (members : Array Syntax) : Array Name := Id.run do
  let names := members.map memberDeclaredNames
  let edges := members.map fun member =>
    let references := memberReferences member
    (Array.range members.size).filter fun j => names[j]!.any references.contains
  -- 深さ優先で、たどっている途中の番号に戻る辺を探す。
  let rec visit (path : Array Nat) (i : Nat) (fuel : Nat) : Option (Array Nat) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      match path.idxOf? i with
      | some k => some ((path.extract k path.size).push i)
      | none => edges[i]!.findSome? fun j => visit (path.push i) j fuel
  for i in [0:members.size] do
    if let some cycle := visit #[] i (members.size + 1) then
      return cycle.filterMap fun j => names[j]![0]?
  return #[]

/-- クラス本体で名前だけで参照できるもの。 -/
structure Scope where
  /-- そのクラスの値を表す名前。内側のクラスでは self、外側のクラス C では C.self と書く。 -/
  selfName : Name
  members : Array Name
  parameters : Array Name
  deriving Inhabited

/-- 型の中で名前だけで書いたメンバー x を、self.x または外側の C.self.x と読む。
    scopes は内側のクラスから順に並べ、同じ名前は内側のものを優先する。
    射影 e.x のフィールド名、名前付き引数 (x := e) と構造体の値 { x := e } のフィールド名は置き換えない。 -/
partial def withImplicitSelf (scopes : Array Scope) (bound : Array Name) (stx : Syntax) :
    Syntax :=
  if stx.isIdent then
    let root := stx.getId.getRoot
    if bound.contains root then stx
    else match scopes.findIdx? fun scope =>
        scope.members.contains root || scope.parameters.contains root with
      | none => stx
      | some 0 =>
        if scopes[0]!.parameters.contains root then stx
        else mkIdentFrom stx (`self ++ stx.getId)
      | some i => mkIdentFrom stx (scopes[i]!.selfName ++ stx.getId)
  else if stx.isOfKind ``Parser.Term.proj then
    stx.setArg 0 (withImplicitSelf scopes bound stx[0])
  else if stx.isOfKind ``Parser.Term.namedArgument then
    stx.setArg 3 (withImplicitSelf scopes bound stx[3])
  else if stx.isOfKind ``Parser.Term.structInstLVal then stx
  else stx.modifyArgs (·.map (withImplicitSelf scopes bound))

/-- クラスの引数、ヘッダー、メンバーの型に、省略した self. と C.self. を補う。内部クラスにも再帰的に適用する。
    implements の型の値 toX も、メンバーとして名前だけで書ける。 -/
partial def resolveClass (scopes : Array Scope) (selfName : Name)
    (parameters header members : Array Syntax) :
    CommandElabM (Array Syntax × Array Syntax × Array Syntax) := do
    let mut own : Scope := { selfName, members := #[], parameters := #[] }
    -- (名前 : 型) と {名前 : 型} は型が 3 番目、[型] は型が 1 番目の子である。
    let mut resolvedParameters := #[]
    for parameter in parameters do
      let index := if parameter[1].isIdent then 3 else 1
      let typeSyntax := parameter[index]
      resolvedParameters := resolvedParameters.push (parameter.setArg index
        (withImplicitSelf (#[own] ++ scopes) (boundNames typeSyntax) typeSyntax))
      if parameter[1].isIdent then
        own := { own with parameters := own.parameters.push parameter[1].getId }
    -- implements の型の値 toX は、位置が型を読むまで決まらないので、本体の先頭から名前だけで書けるものとする。
    -- 値ができる前に使うと、展開のときにエラーにする。
    for entry in header do
      if let some valueName ← writtenImplementationName? entry then
        own := { own with members := own.members.push valueName }
    -- ヘッダーの型は本体のメンバーを参照するので、本体のメンバー名をすべて使う。
    -- field と def の子は、修飾子、キーワード、名前の順に並ぶ。
    let memberNames := members.filterMap fun member =>
      if member[1].isToken "field" || member[1].isToken "def" then
        some member[2].getId
      else none
    let headerScopes := #[{ own with members := own.members ++ memberNames }] ++ scopes
    -- 書いた順によらずに読むときは、メンバーの型でも、すべてのメンバーの名前に self. を補う（自身の名前は除く）。
    let allNames ← reorderEnabled
    let later (name : Name) : Array Name :=
      if allNames then memberNames.filter (· != name) else #[]
    let resolvedHeader := header.map fun entry =>
      withImplicitSelf headerScopes (boundNames entry) entry
    let mut resolvedMembers := #[]
    for member in members do
      if member[1].isToken "field" then
        let scope := { own with members := own.members ++ later member[2].getId }
        resolvedMembers := resolvedMembers.push (member.setArg 3
          (withImplicitSelf (#[scope] ++ scopes) (boundNames member[3]) member[3]))
        own := { own with members := own.members.push member[2].getId }
      else if member[1].isToken "def" then
        -- メソッドの引数は、戻り値の型でも束縛変数として扱う。本体は書き換えない。
        let bound := boundNames member[3] ++ boundNames member[4]
        let scope := { own with members := own.members ++ later member[2].getId }
        resolvedMembers := resolvedMembers.push ((member
          |>.setArg 3 (withImplicitSelf (#[scope] ++ scopes) bound member[3]))
          |>.setArg 4 (withImplicitSelf (#[scope] ++ scopes) bound member[4]))
        own := { own with members := own.members.push member[2].getId }
      else if isClassKeyword member[0] then
        -- 内部クラスの子は、class、名前、引数、[implements、ヘッダー、]「:」、メンバーの順に並ぶ。
        let hasHeader := member.getNumArgs == 7
        let headerIndex := 4
        let membersIndex := if hasHeader then 6 else 4
        let nestedHeader := if hasHeader then member[headerIndex].getArgs.filter (!·.isAtom) else #[]
        let outer := { own with members := own.members ++ later .anonymous }
        let (nestedParameters, nestedHeader, nestedMembers) ←
          resolveClass (#[outer] ++ scopes) (member[1].getId ++ `self)
            member[2].getArgs nestedHeader member[membersIndex].getArgs
        let mut resolved := member
          |>.setArg 2 (mkNullNode nestedParameters)
          |>.setArg membersIndex (mkNullNode nestedMembers)
        if hasHeader then
          resolved := resolved.setArg headerIndex
            (mkNullNode (Syntax.mkSep nestedHeader (mkAtom ",")).getArgs)
        resolvedMembers := resolvedMembers.push resolved
      else
        resolvedMembers := resolvedMembers.push member
    return (resolvedParameters, resolvedHeader, resolvedMembers)

/-- private を付けた内部クラスを、ふつうの内部クラスの構文に直し、その名前を集める。
    owner は members を持つクラスの名前である。 -/
partial def withoutPrivateClasses (owner : Name) (members : Array Syntax) :
    Array Syntax × NameSet := Id.run do
  let mut result := #[]
  let mut names : NameSet := {}
  for member in members do
    let mut member := member
    if member.isOfKind ``privateNestedClass || member.isOfKind ``privateNestedClassImplements then
      let kind := if member.isOfKind ``privateNestedClass then ``nestedClass
        else ``nestedClassImplements
      member := Syntax.node .none kind (member.getArgs.extract 1 member.getNumArgs)
      names := names.insert (owner ++ member[1].getId)
    if member.isOfKind ``nestedClass || member.isOfKind ``nestedClassImplements then
      let membersIndex := if member.getNumArgs == 7 then 6 else 4
      let (inner, innerNames) :=
        withoutPrivateClasses (owner ++ member[1].getId) member[membersIndex].getArgs
      member := member.setArg membersIndex (mkNullNode inner)
      for innerName in innerNames do
        names := names.insert innerName
    result := result.push member
  return (result, names)

/-- prop、lemma、static lemma を、印 proposition% を付けた field、def、static def に直す。
    内部クラスのメンバーにも適用する。 -/
def withoutPropositionKeywords (member : Syntax) : CommandElabM Syntax :=
  member.replaceM fun node => do
    match node with
    | `(member| $modifiers:memberModifier* prop $name:ident $[: $type:term]?) =>
      let modifiers := modifiers.push (← `(memberModifier| proposition%))
      return some (← `(member| $modifiers:memberModifier* field $name:ident $[: $type]?))
    | `(member| $modifiers:memberModifier* lemma $name:ident $binders:bracketedBinder*
        $[: $type:term]? := $body:term) =>
      let modifiers := modifiers.push (← `(memberModifier| proposition%))
      return some (← `(member| $modifiers:memberModifier* def $name:ident $binders:bracketedBinder*
        $[: $type]? := $body))
    | `(member| $modifiers:memberModifier* static lemma $name:ident $binders:bracketedBinder*
        : $type:term := $body:term) =>
      let modifiers := modifiers.push (← `(memberModifier| proposition%))
      return some (← `(member| $modifiers:memberModifier* static def $name:ident
        $binders:bracketedBinder* : $type := $body))
    | _ => return none

end ObjectClass
