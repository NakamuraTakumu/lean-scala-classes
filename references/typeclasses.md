# ObjectClass 型クラスと可視性

本ファイルは、`implements` と `override`、`instance def`、`trait`、`private` の構文と挙動をまとめる。基本構文は [basics.md](basics.md)、証明の分離は [proofs.md](proofs.md)、メンバー参照規則（規則 1〜4）とエラーの正本は [rules-and-errors.md](rules-and-errors.md) にある。さらなる使用例は [lean/ObjectClassTests.lean](../lean/ObjectClassTests.lean) を参照。

## 代表例

次の例は、`trait` で `implements` と `override` を使い、`toCategory` を本体の `instance` として利用し、既存の値から構成する基本形である。

```lean
trait Pointed (J : Type) implements Category.{0} J:
  override field Hom : J → J → Type
  override field id : (a : J) → Hom a a
  override field comp : {a b c : J} → Hom a b → Hom b c → Hom a c
  override prop id_comp : ∀ {a b : J} (f : Hom a b), comp (id a) f = f
  override prop comp_id : ∀ {a b : J} (f : Hom a b), comp f (id b) = f
  override prop assoc : ∀ {a b c d : J} (f : Hom a b) (g : Hom b c) (h : Hom c d),
      comp (comp f g) h = comp f (comp g h)
  field point : J
  def loop : point ⟶ point := 𝟙 self.point

example (J : Type) [Pointed J] {a b : J} (f : a ⟶ b) : 𝟙 a ≫ f = f := Category.id_comp f

abbrev Pointed.ofCategory (J : Type) [C : Category.{0} J] (p : J) : Pointed J :=
  { C with point := p }
example (J : Type) [C : Category.{0} J] (p : J) :
    @Pointed.toCategory J (Pointed.ofCategory J p) = C := rfl
```

---

## `implements` と `override`

クラスや `trait` が Lean の型クラス（または構造体）を実装するには、ヘッダーに `implements 型` をコンマ区切りで並べる。

- **型の書き方**：構造体名から書いても（`Category.{0} Obj`）、値から書いてもよい（メンバー `toFunctor` の `toFunctor.Faithful`、引数 `F : C ⥤ D` の `F.Faithful`）。`open` により名前が 2 つの宣言を指す場合は型として読める方に決まる。後の型は前の型の実装を `instance` としても値 `toX` としても使える。
- **`override` メンバー**：`override` を付けたメンバーが同名の型クラスフィールド（親構造体から受け継いだ `Hom`、`id`、`comp` 等も含む）を与える。型は、フィールドなら型クラスのほかのフィールドに依存しないとき省略でき、メソッドなら本体から推論される。
- **未 `override` フィールドの扱い**：命題のフィールドは型クラスの既定値（Mathlib の `cat_disch` 等）を使わず、`deferred`（証明責務 `C.toX.フィールド名`）または対応する `fill` で埋める（[proofs.md](proofs.md)）。命題でないフィールドは型クラスの既定値で埋め、既定値がなければエラーになる。
- **生成される値 `C.toX` と `instance` 登録**：実装型ごとに値 `C.toX`（`X` は型先頭名の末尾）を作る。型クラスならクラス外でも `inferInstance` で引けるよう `instance` に登録するが、次の場合は登録せず値 `C.toX` だけを作る。
  - 型クラスでない構造体
  - 実装する型が `self` を含まない場合（例：内部クラスの `implements Inhabited Nat`）
  - 型にもほかの `instance 引数` にも現れず Lean 4.35 が推論できない引数を持つ場合
  - ※フィールドのないクラスは `self` を取らないため、クラスの引数が実装型から決まれば登録される（[basics.md](basics.md)）。
- **クラス本体内での `toX` の生成時点と利用**：命題でないフィールドと本体のどこかで `override` する命題フィールドをすべて `override` したことを**与え終える**といい、その直後に `toX` を作る。本体のメンバーと内部クラスは `toX` をほかのメソッドと同じように値・`instance` として使える（本体処理中は `letI` で組み立て、内部クラスは取り込んだ値から組み立てて `implements` 型や `C.D.Class.toX` でも使える）。生成時点の規則は次の 3 点である。
  - 法則を省いても生成時点は変わらない（省いた場合の制限は [proofs.md](proofs.md)・[rules-and-errors.md](rules-and-errors.md) 規則 3・4）。
  - ほかの型の実装を `instance` として使う型の実装は、`implements` の並びによらず依存先の実装の後に作る。
  - フィールドを 1 つも `override` しない型や非命題フィールドを既定値に任せた型（**与え終えることのない型**）の実装は本体の後に作るため、クラスの外でのみ使える（このときもほかの型の実装を使える）。

---

## `instance def`

メソッドに `instance` を付けると（`instance def`、`instance lemma`）、その値が本体メンバーと内部クラスで `instance` として働く。引数ごとに値が決まる型クラス（例：`instance def edgeAdd (a b : Vertex) : Add (Edge a b)`）や Mathlib の構成関数で作る型クラスなど、`implements` で実装できない型クラスに使う。

- **読む順**：`instance` を使うメンバーは書いた位置によらず `instance def` の後に読む（クラス外にも同型 `instance` がある場合は [rules-and-errors.md](rules-and-errors.md) 規則 2）。値としてはほかのメソッドと同じように名前で使える。
- **型と引数**：型は型クラスでなければならない。引数は `(x : T)` か `[T]` のみで、暗黙の引数 `{x : T}` は使えない（使う側は引数を書かず Lean の `instance` 探索が型から決める）。
- **付与可能メンバー**：`def` と `lemma` に付けられ、`private` と併用できる。`field`、`prop`、`static def`、`override` には付けられない。
- **クラス外登録と構造体後決定**：型から `self`（フィールドのないクラスではクラスの引数）が決まるなど Lean が登録できる形ならクラス外でも `instance` になり、それ以外は値 `C.f` のみを作る。`deferred` を含むかクラス値そのものを使う場合は構造体の後で決まる（[rules-and-errors.md](rules-and-errors.md) 規則 3・4）。

---

## `trait`

`class` の代わりに `trait` と書くと、同じ本体構文・参照規則（[rules-and-errors.md](rules-and-errors.md)）のまま Lean の型クラスを定義する。`class` との違いは次の 2 点である。

- 構造体を `structure` ではなく Lean の `class … where` で宣言する（値を `instance` として置ける。フィールドが `prop` だけの `trait` は `Prop` に値を持つ型クラスになる）。
- メソッドと `C.toX` は `self` を `instance 引数` `[self : C …]` として取る。呼び出しは `instance` から名前で呼ぶ（`Magma.square x`）か、値を名前で受けてドットで呼ぶ（`m.square x`）。

継承・実装・内部 `trait` の扱いは次のとおりである。

- **`implements` による継承風定義**：Lean の `extends` と異なり、親型クラスのフィールドは `override` メンバーとして本体に書き直す。実装 `C.toX` は `[self : C …]` を取る `instance` として登録され（法則省略時は証明責務付き）、既存の親値 `C` からは `{ C with … }` で構成でき取り出した親値は元と定義上一致する。親を構造体に持たせずクラス引数 `[Category.{0} J]` として受け取る形にも書ける。
- **登録できない実装と `class` からの実装**：`trait` の引数が実装型から決まらない場合（例：`trait Shifted (n : Nat) implements Magma Nat:` の `n`）はクラス外の `instance` に登録せず値 `C.toX` のみを作る（本体内では規則 2 のとおり働く。`instance def` も同様）。`trait` は Lean の型クラスなので、`class` の `implements` にもそのまま書ける。
- **内部 `trait`**：クラスや `trait` の本体にも `trait` や `private trait` を書ける。外側のメンバーを使う場合は `C.D.Class` と `def C.D (self : C)` に展開され（[basics.md](basics.md)）、前提は `[m : s.Marked]`、メソッドは `m.pair` のように値から呼ぶ（名前だけでは取り込んだ外側メンバーが決まらない）。
- **制限**：`provided C.f` を使うときは暗黙引数・`instance 引数` が残るため `(provided C.f) (J := J)` のように名前で渡す。また `trait` は `import ObjectClass` したファイルで予約語になる。

---

## `private`

`private` を付けたフィールド、メソッド、`static def`、内部クラス（`private class` / `private trait`）は、Scala と同じくそのクラスの本体と内部クラス（内部クラスの場合は兄弟の内部クラスも含む）からのみ参照でき、ほかのクラスから参照するとエラーになる。修飾子は `private override def` のように重ねられる。

- **外側から内側への禁止と値構築**：外側のクラスからも内部クラスの `private` メンバーは参照できない。一方、`private field` にほかのクラスから値を与えて構造体を構築することは可能で、禁止されるのはそのフィールドを読むことである。
- **検査の範囲**：検査対象は ObjectClass のクラスが生成する宣言（フィールド型、メソッド型・本体、`static def`、`toX`）の明示的な参照に限る。
  - 推論された暗黙引数・`instance 引数` の中（内部クラスが外側の `private field` を暗黙に取り込む場合など）はエラーにしない。
  - `private` メンバーは Lean の `private` 宣言にはしないため、素の Lean コード（証明や構成ファイル）からは名前で参照できる。
  - `private` な内部クラスが外側の公開メンバーの型に現れることは検査しない（ほかのクラスはその公開メンバーを使えるが、内部クラスのメンバーは読めない）。
