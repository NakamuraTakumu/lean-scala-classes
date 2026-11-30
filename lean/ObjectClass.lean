import ObjectClass.Class

/-
class の本体に field と def を並べるための構文。
field は structure のフィールド、def は名前空間内の通常の定義になる。
型が命題であるメンバーは、field の代わりに prop、def の代わりに lemma で宣言する。
prop は条件、lemma は証明であり、lemma は theorem になる。キーワードと型が合わなければエラーにする。
def は値 self を受け取るメソッドであり、static def は self を取らず、宣言した引数だけから値や型を定める。
入れ子の class は、外側のクラスの名前空間に定義する。
内部クラスは外側の先行メンバー x を C.self.x として参照でき、参照した外側の引数とフィールドを
自身の引数として取り込む。取り込む内部クラス D の構造体は C.D.Class とし、C.D は外側の値から
D の型を返すメソッドにする。外側の本体の D は、このメソッド self.D として読む。
外側の値そのもの（C.self）か、証明を後回しにした外側のメソッドを使う内部クラスは、外側のメンバーを
取り込まず、外側の値を引数に取る。その構造体は、外側の構造体の後に宣言する。
implements は、クラスが実装する型クラス（構造体）の型をヘッダーに並べる。
本体で override を付けたメンバーは、名前が同じ型クラスのフィールドを与える。
型クラスごとに、override したメンバーから値 C.toX を作り、型クラスなら instance に登録する。
ただし、self を推論できず Lean が instance として登録できないとき（実装する型が self を含まないとき）は、値 C.toX だけを作る。
型クラスのフィールドをすべて override したあとは、後続のメンバーと内部クラスの中で、その値を instance として使える。
override したフィールドの型は、ほかのフィールドに依存しなければ省略でき、型クラスのフィールドの型を使う。
private を付けたメンバーは、Scala の private と同じく、そのクラスの本体と内部クラスからだけ参照できる。
ほかのクラス（外側のクラスを含む）の型や本体で参照すると、エラーにする。素の Lean のコードからの参照は検査しない。
メソッドごとに、本体を一度だけ持つ補助の定義 m._impl を、使う引数とフィールドだけの関数として作る。
後続のフィールドの型と内部クラスでは、メソッドの本体を書き写さず、補助の定義の適用を let で束縛して使う。
本体に誤りがあっても、エラーから回復した補助の定義を残し、エラーはそこで一度だけ報告する。
保存項目は増やさず、宣言の大きさはメンバーの数に比例する。
生成するメソッドには reducible を付け、型の照合時にも定義を展開できるようにする。
証明の位置に deferred と書くと、その位置の命題を証明責務にする。証明責務は、命題の証明を一つもつ型クラスであり、
宣言はそれを instance の引数に取る。証明責務をもつ宣言を使う宣言は、instance の解決で証明責務を引き継ぐ。
証明は、別のファイルで provide によって instance として与える。
または、クラスのファイルが import するモジュールに fill で証明を書く。fill のある位置では、その証明をその場で検査して使い、
証明責務を作らない。
-/

open Lean Elab Command Parser.Command

namespace ObjectClass

section StructEllipsis
open Meta Term

/-- 構造体 structureName の祖先のうち、射影の名前が parent（toX の形）であるものの、すべてのフィールド。
    構造体の値で toX := … と書くと、その祖先のフィールドをすべて与えたことになる。 -/
partial def parentFields? (env : Environment) (structureName parent : Name) : Option (Array Name) :=
  (getStructureParentInfo env structureName).findSome? fun info =>
    let isParent := match info.projFn with
      | .str _ last => Name.mkSimple last == parent
      | _ => false
    if isParent then
      some (getStructureFieldsFlattened env info.structName (includeSubobjectFields := true))
    else parentFields? env info.structName parent

/-- 構造体 structureName の命題のフィールドのうち、構造体の値のフィールド fields で与えていないもの。
    親の構造体をまとめて与えたとき（toX := …）は、その親のフィールドもすべて与えてある。 -/
def omittedPropFields (structureName : Name) (fields : Array Syntax) : TermElabM (Array Name) := do
  let env ← getEnv
  let mut given : Array Name := #[]
  for entry in fields do
    unless entry[0][0].isIdent do continue
    let name := entry[0][0].getId.eraseMacroScopes
    given := given.push name.getRoot
    if name.isAtomic && entry[0][1].getNumArgs == 0 then
      if let some covered := parentFields? env structureName name then given := given ++ covered
  let mut omitted : Array Name := #[]
  for fieldName in getStructureFieldsFlattened env structureName (includeSubobjectFields := false) do
    if given.contains fieldName then continue
    let some owner := findField? env structureName fieldName | continue
    let some projection := getProjFnForField? env owner fieldName | continue
    if ← forallTelescopeReducing (← getConstInfo projection).type fun _ type => isProp type then
      omitted := omitted.push fieldName
  return omitted

/-- （このモジュールの中の構造体の値に効かないよう、ファイルの最後に置く。）
    証明を後回しにする宣言の中で、末尾に `..` をもつ構造体の値 `{ x := …, .. }` を読む。
    書かなかった命題のフィールドに `p := deferred p` を足してから、Lean の通常の展開に任せる。
    命題のフィールドの既定値（`by cat_disch` など）は使わない。 -/
@[term_elab Lean.Parser.Term.structInst] def elaborateStructEllipsis : TermElab := fun stx expectedType? => do
  -- `..` がないか、`{ s with … }` の形なら、通常の展開に任せる。
  unless stx[3][0].getNumArgs > 0 && stx[1].getNumArgs == 0 do throwUnsupportedSyntax
  unless (← getOptions).getBool holesOption do throwUnsupportedSyntax
  let some expectedType := expectedType? | throwUnsupportedSyntax
  tryPostponeIfMVar expectedType
  let some structureName := (← whnfR (← instantiateMVars expectedType)).getAppFn.constName?
    | throwUnsupportedSyntax
  unless isStructure (← getEnv) structureName do throwUnsupportedSyntax
  let fields := stx[2][0].getSepArgs
  let mut added : Array Syntax := #[]
  for fieldName in ← omittedPropFields structureName fields do
    let name := mkIdentFrom stx fieldName
    added := added.push (← `(Parser.Term.structInstField| $name:ident := deferred $name)).raw
  if added.isEmpty then throwUnsupportedSyntax
  let stx := stx.setArg 2 (stx[2].setArg 0 (withSeparators stx (fields ++ added)))
  withMacroExpansion stx stx <| elabTerm stx expectedType?

/-- fill を足した `..` の構造体の値 `fill_ellipsis% [キー,*] { x := …, p := 証明, .. }` を読む。
    足したフィールド（末尾のキーの数だけ）のうち、この構造体の、書かなかった命題のフィールドだけを残す。
    書かなかった命題のフィールドで、fill のないものがあれば、エラーにする（既定値は使わない）。 -/
@[term_elab fillEllipsis] def elaborateFillEllipsis : TermElab := fun stx expectedType? => do
  let keys := stx[2].getSepArgs.filterMap (·.isStrLit?)
  let struct := stx[4]
  let some expectedType := expectedType? | throwError "fill: `..` の構造体の型が分からない"
  tryPostponeIfMVar expectedType
  let some structureName := (← whnfR (← instantiateMVars expectedType)).getAppFn.constName?
    | throwError "fill: `..` の構造体の型が分からない"
  unless isStructure (← getEnv) structureName do throwError "fill: `..` の型が構造体ではない"
  let fillKeys := (fillExt.getState (← getEnv)).foldl (init := #[]) fun found key _ =>
    if keys.contains (toString key) then found.push key else found
  let fields := struct[2][0].getSepArgs
  let written := fields.extract 0 (fields.size - keys.size)
  let addedFields := fields.extract (fields.size - keys.size) fields.size
  let nameOf (entry : Syntax) : Name := entry[0][0].getId.eraseMacroScopes
  let omitted ← omittedPropFields structureName written
  let kept := addedFields.filter fun entry => omitted.contains (nameOf entry)
  let missing := omitted.filter fun name => !kept.any (nameOf · == name)
  unless missing.isEmpty do
    let prefixName := (fillKeys[0]?.map (·.getPrefix)).getD .anonymous
    let names := MessageData.joinSep (missing.map fun name => m!"{prefixName ++ name}").toList "、"
    throwErrorAt struct[3] m!"`..` で省いた命題のフィールドに fill がない：{names}。一つのメンバーの `..` は、fill ですべて埋めるか、fill を使わずに provide で与える"
  for entry in kept do
    if let some key := fillKeys.find? (·.componentsRev.head! == nameOf entry) then markFillUsed key
  let struct := struct.setArg 2 (struct[2].setArg 0 (withSeparators struct (written ++ kept)))
  withMacroExpansion stx struct <| elabTerm struct expectedType?

end StructEllipsis

end ObjectClass
