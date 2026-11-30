import Lean

open Lean Elab Command Parser.Command

namespace ObjectClass

/-! クラス本体の構文。 -/

declare_syntax_cat member
declare_syntax_cat memberModifier
declare_syntax_cat classParameter

syntax "private" : memberModifier
syntax "override" : memberModifier
/-- メソッドに付ける。その位置より後のメンバーと内部クラスで、メソッドの値が instance として働く。 -/
syntax "instance" : memberModifier
syntax "(" ident " : " term ")" : classParameter
syntax "{" ident " : " term "}" : classParameter
syntax "[" term "]" : classParameter

syntax memberModifier* "field " ident (" : " term)? : member
syntax memberModifier* "def " ident bracketedBinder* (" : " term)? " := " term : member
syntax memberModifier* "static " "def " ident bracketedBinder* " : " term " := " term : member
/-- prop と lemma を field と def に直すときに付ける印。 -/
syntax "proposition%" : memberModifier
syntax (name := propMember) memberModifier* "prop " ident (" : " term)? : member
syntax (name := lemmaMember)
  memberModifier* "lemma " ident bracketedBinder* (" : " term)? " := " term : member
syntax (name := staticLemmaMember)
  memberModifier* "static " "lemma " ident bracketedBinder* " : " term " := " term : member
syntax (name := nestedClass) withPosition(("class " <|> "trait ") ident classParameter* " :"
  ppIndent(ppLine colGt many1Indent(member))) : member
syntax (name := nestedClassImplements) withPosition(
  ("class " <|> "trait ") ident classParameter* " implements " term,+ " :"
  ppIndent(ppLine colGt many1Indent(member))) : member
syntax (name := privateNestedClass) withPosition("private " ("class " <|> "trait ") ident classParameter* " :"
  ppIndent(ppLine colGt many1Indent(member))) : member
syntax (name := privateNestedClassImplements) withPosition(
  "private " ("class " <|> "trait ") ident classParameter* " implements " term,+ " :"
  ppIndent(ppLine colGt many1Indent(member))) : member

/-- 内部クラスの先頭のキーワード（class か trait）。構文の `("class " <|> "trait ")` は、トークンを一つ包んだ節になる。 -/
def classKeyword? (stx : Syntax) : Option String :=
  let token := if stx.getNumArgs == 1 then stx[0] else stx
  if token.isToken "class" then some "class" else if token.isToken "trait" then some "trait" else none

/-- 内部クラスの先頭のキーワード（class か trait）か。 -/
def isClassKeyword (stx : Syntax) : Bool := (classKeyword? stx).isSome

/-- 内部クラスの先頭のキーワードが trait か。 -/
def isTraitKeyword (stx : Syntax) : Bool := classKeyword? stx == some "trait"

syntax (name := objectClass) withPosition("class " ident classParameter* " :"
  ppIndent(ppLine colGt many1Indent(member))) : command
syntax (name := objectClassImplements) withPosition(
  "class " ident classParameter* " implements " term,+ " :"
  ppIndent(ppLine colGt many1Indent(member))) : command

syntax (name := objectTrait) withPosition("trait " ident classParameter* " :"
  ppIndent(ppLine colGt many1Indent(member))) : command
syntax (name := objectTraitImplements) withPosition(
  "trait " ident classParameter* " implements " term,+ " :"
  ppIndent(ppLine colGt many1Indent(member))) : command

/-- 型の並び types のうち、フィールド name を持つ構造体の、そのフィールドの型。
    override したフィールドの型を省略したときに使う。 -/
syntax (name := overrideType) "override_type% " "[" term,* "]" ident : term

/-- フィールドのないクラスの単独の self。読むとエラー str を報告する（メンバーの読みはエラーから回復する）。 -/
syntax (name := noValueTerm) "no_value% " str : term

/-- メンバーの修飾子 private、override、instance と、prop と lemma の印 proposition% を読む。
    private、override、proposition%、instance の順に返す。 -/
def readModifiers (modifiers : Array (TSyntax `memberModifier)) :
    CommandElabM (Bool × Bool × Bool × Bool) := do
  let mut isPrivate := false
  let mut isInstance := false
  let mut isOverride := false
  let mut isProposition := false
  for modifier in modifiers do
    if modifier.raw[0].isToken "private" then
      if isPrivate then throwErrorAt modifier "Duplicate modifier 'private'"
      isPrivate := true
    else if modifier.raw[0].isToken "override" then
      if isOverride then throwErrorAt modifier "Duplicate modifier 'override'"
      isOverride := true
    else if modifier.raw[0].isToken "instance" then
      if isInstance then throwErrorAt modifier "Duplicate modifier 'instance'"
      isInstance := true
    else if modifier.raw[0].isToken "proposition%" then
      isProposition := true
    else
      throwUnsupportedSyntax
  return (isPrivate, isOverride, isProposition, isInstance)

end ObjectClass
