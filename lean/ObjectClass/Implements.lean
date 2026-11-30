import ObjectClass.Syntax

open Lean Elab Command Parser.Command

namespace ObjectClass

/-! implements の型の解決と、override したフィールドの型。 -/

/-- 型を elaborate できて、フィールド name を持つ構造体の型であれば、その型を返す。 -/
def structureWithField? (type : Term) (name : Name) : Term.TermElabM (Option Expr) := do
  let some t ← (try some <$> Term.withoutErrToSorry (Term.elabType type) catch _ => pure none)
    | return none
  let t ← Meta.whnfR (← instantiateMVars t)
  let some structureName := t.getAppFn.constName? | return none
  let env ← getEnv
  if isStructure env structureName &&
      (getStructureFieldsFlattened env structureName (includeSubobjectFields := false)).contains name then
    return some t
  else
    return none

@[term_elab overrideType] def elabOverrideType : Term.TermElab := fun stx _ => do
  match stx with
  | `(override_type% [$types,*] $name:ident) =>
    let found ← types.getElems.filterMapM (structureWithField? · name.getId)
    match found with
    | #[t] =>
      Meta.withLocalDeclD `inst t fun inst => do
        let type ← instantiateMVars (← Meta.inferType (← Meta.mkProjection inst name.getId))
        if type.containsFVar inst.fvarId! then
          throwErrorAt name
            "The type of '{name}' depends on other fields of the implemented class; specify it here"
        return type
    | #[] => throwErrorAt name "'{name}' is not a field of any class in implements"
    | _ => throwErrorAt name "'{name}' is a field of more than one class in implements"
  | _ => throwUnsupportedSyntax

/-- 型の先頭の定数。let と letI を外し、記法を展開してから探す。 -/
partial def headIdent? (stx : Syntax) : Option Ident :=
  if stx.isIdent then some ⟨stx⟩
  else if stx.isOfKind ``Parser.Term.app || stx.isOfKind ``Parser.Term.explicitUniv then headIdent? stx[0]
  else if stx.isOfKind ``Parser.Term.paren then headIdent? stx[1]
  else if stx.isOfKind ``Parser.Term.letI || stx.isOfKind ``Parser.Term.«let» then
    headIdent? stx[stx.getNumArgs - 1]
  else none

/-- implements の型が名前で書いた構造体なら、その名前とフィールドの名前を返す。 -/
def resolveImplemented? (type : Term) : CommandElabM (Option (Name × Array Name)) := do
  let expanded ← liftMacroM (expandMacros type)
  let some head := headIdent? expanded | return none
  let some structureName ← (try some <$> resolveGlobalConstNoOverload head catch _ => pure none)
    | return none
  let env ← getEnv
  unless isStructure env structureName do return none
  return some (structureName,
    getStructureFieldsFlattened env structureName (includeSubobjectFields := false))

/-- 構造体 structureName の値が命題か（`Functor.Faithful` のような、命題の型クラス）。その値は theorem にする。 -/
def isPropStructure (structureName : Name) : CommandElabM Bool := liftTermElabM do
  Meta.forallTelescopeReducing (← getConstInfo structureName).type fun _ result => pure result.isProp

/-- 型の先頭に書いた名前。`F.Braided` のように値から始まる書き方では、最後の名前を返す。 -/
partial def writtenHead? (stx : Syntax) : Option Name :=
  if stx.isIdent then some stx.getId.eraseMacroScopes
  else if stx.isOfKind ``Parser.Term.app || stx.isOfKind ``Parser.Term.explicitUniv then writtenHead? stx[0]
  else if stx.isOfKind ``Parser.Term.paren || stx.isOfKind ``Parser.Term.explicit then writtenHead? stx[1]
  else if stx.isOfKind ``Parser.Term.proj then
    if stx[2].isIdent then some stx[2].getId.eraseMacroScopes else none
  else if stx.isOfKind ``Parser.Term.letI || stx.isOfKind ``Parser.Term.«let» then
    writtenHead? stx[stx.getNumArgs - 1]
  else none

/-- implements の型 type の値の名前 toX を、型を読む前に構文から決める。X は、型の先頭に書いた名前の最後の部分である。
    クラスの本体で toX を名前だけで書けるように、省略した self. を補う段階で使う。 -/
def writtenImplementationName? (type : Syntax) : CommandElabM (Option Name) := do
  let expanded ← (try liftMacroM (expandMacros type) catch _ => pure type)
  match writtenHead? expanded with
  | some (.str _ last) => return some (Name.mkSimple ("to" ++ last))
  | _ => return none

/-- 構造体 structureName のフィールド fieldName の型が命題か（親の構造体から来たフィールドも見る）。 -/
def isPropField (structureName fieldName : Name) : CommandElabM Bool := liftTermElabM do
  let env ← getEnv
  let some owner := findField? env structureName fieldName | return false
  let some projection := getProjFnForField? env owner fieldName | return false
  Meta.forallTelescopeReducing (← getConstInfo projection).type fun _ type => Meta.isProp type


end ObjectClass
