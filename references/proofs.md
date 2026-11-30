# ObjectClass 証明の分離（`deferred` と `fill`）

本ファイルは、人が読むファイルから証明を切り離すための 2 つの仕組み――証明責務として後から与える **`deferred` / `provide`** と、import した別ファイルからその位置で埋める **`fill`**――の構文と制限をまとめる。設計上の使い分けは [SKILL.md](../SKILL.md) II.4 節、メンバー参照規則（規則 1〜4）は [rules-and-errors.md](rules-and-errors.md) にある。さらなる使用例は [lean/ObjectClassTests.lean](../lean/ObjectClassTests.lean) と [lean/ObjectClassTests/Fills.lean](../lean/ObjectClassTests/Fills.lean) を参照。

## 代表例

次の例は、人が読むファイルで法則の省略と `deferred` を使い、別ファイルの `fill` で埋める例である（`provide` を使う場合は、`Grid.lean` から証明ファイルを import せず、逆に `Grid.lean` を import した `Grid-p.lean` で `provide Grid.last.le := …` と書く）。

```lean
-- Ex/Grid.lean（人が読むファイル）
import ObjectClass
import Ex.«Grid-fill»

class Mag (X : Type) where
  mul : X → X → X
  comm : ∀ a b, mul a b = mul b a

class Grid implements Mag Nat:
  override def mul (a b : Nat) : Nat := a + b
  field size : Nat
  def last : {n : Nat // n ≤ self.size} := ⟨self.size, deferred le⟩
  field cell : Fin (last.val + 1)

-- Ex/Grid-fill.lean（fill による証明ファイル）
import ObjectClass

fill Grid.toMag.comm := fun a b => Nat.add_comm a b
fill Grid.last.le := Nat.le_refl self.size
```

`fill` で埋めた場合、`Grid.toMag : Grid → Mag Nat` と `Grid.last : (self : Grid) → { n // n ≤ self.size }` のように証明責務の引数が型に出ず、法則省略後の `field size` や `last` を参照する `field cell` もそのまま書ける。

---

## 証明の後回し（`deferred` と `provide`）

証明の位置に `deferred` と書くと、その位置の命題を推論して命題の証明 `out` を 1 つ持つ型クラス `o.Obligation` を作り、宣言はそれを先頭の `instance 引数` `[o.Obligation]`（**証明責務**）として取る。

### 書ける場所・命題・名前・引き継ぎ

- **書ける場所**：クラスの `def`・`lemma`（`override` 含む）、`static def`・`static lemma`、トップレベルの `theorem 名前 引数* : 型 := 本体` と `def 名前 引数* : 型 := 本体`（前に置けるのは doc コメントのみ）。命題でない位置、フィールドの型、`example`、`instance` には書けない。
- **証明責務の命題**：穴の位置で見える局所変数（宣言の引数、`self`、`fun` で束縛した変数）すべてに `∀` を付けた命題になる（フィールドのないクラスでは `self` が付かない）。
- **証明責務の名前**：宣言名に穴の名前を続けたもの（例：`Ops.compose.mono`）。穴の名前は次の優先順で決まる。
  1. `deferred 名前`（同じ行に続けて書いた名前）
  2. 穴を囲む最も内側の構造体フィールド名、または名前付き引数 `(名前 := …)` の名前
  3. 本体がまるごと `deferred` なら `proof`（型クラス実装後に付く `letI` は越えて見る）
  4. それ以外は `h_1`、`h_2`、…
- **証明責務の引き継ぎ**：証明責務を持つ宣言や `instance` を使う宣言（クラスとそのメンバー、トップレベルの `def`/`abbrev`/`theorem`/`structure`/`inductive`/`instance`（`local instance` 含む）/`example`。修飾子・属性・`mutual`・別ファイルでも可）は、Lean の `instance` 解決を通じて証明責務を自動で引き継ぐ。字面が同じ命題の証明責務は 1 つにまとめ、同名で命題が異なる場合はエラーになる。未提供の証明責務があるファイルでは証明責務を使える状態で宣言を読み、証明責務を持つ `instance` もほかの `instance` と同じ優先順位で候補になる。`deferred` も証明責務付き宣言も使わない宣言は通常どおり展開される。

### `deferred` の省略記法

- **構造体の値（`, ..`）**：クラスメンバー（`def`/`lemma`/`static def`/`static lemma`）の本体で構造体の値の末尾に `, ..` を書くと、書かなかった命題フィールドが `p := deferred` と同じ証明責務（宣言名＋フィールド名）になる。
  - 命題フィールドの既定値（Mathlib の `by cat_disch` 等）は使わず証明責務にする。非命題フィールドは Lean の通常の `..` のまま（既定値か単一化、残るとエラー）。
  - 親構造体をまとめて渡した場合（`{ toMonoidal := m, .. }`）はその親に含まれるフィールドを除外する（多段の親でも同様）。字面が同じ命題フィールドは 1 つにまとめる。
  - `..` の前のコンマは必須（`{ x := self.x .. }` は関数適用と誤読される）。`{ s with … }`、`match` パターンの `{ x, .. }`、および `deferred` を含まないトップレベルの `def`/`theorem` は対象外で Lean 通常の意味のまま。
- **型クラスの法則**：`implements` した型クラスの命題フィールドを `override` しない場合、`override lemma … := deferred` と同様に後回しになり、名前は `C.toX.フィールド名` になる。

### `provide` による証明の付与

- **`provide 証明責務 := 証明`**：宣言を import した別ファイルに書く。証明責務の命題を型に持つ定理を証明責務名で宣言し、型クラス `o.Obligation` の `instance` として登録する。
  - 提供後は Lean の `instance` 解決で自動的に埋まり、ドット記法（`x.m`）もそのまま使える。提供後に書いた宣言は証明責務を引数に取らない（提供前の宣言は型に引数が残るが使う側には見えない）。
  - 証明責務名は現在の名前空間とその親で修飾して探す。命題が別の証明責務に依存する場合は、依存先を先に `provide` する。
- **`provided 宣言`**：以前の書き方（証明責務を埋めた値を返す）。現在は書かなくてよい。

### `deferred` / `provide` の制限

- **構造体の前後の制限**：証明を後回しにしたメソッドと法則を省いた実装 `C.toX` は構造体の後で決まるため、補助定義 `C.f._impl` を作らず、フィールドの型で使えない・読む順で `C.toX` の後にフィールドを置けない・それを使う（または `C.toX` 後の）内部クラスは外側の値を引数に取る（[rules-and-errors.md](rules-and-errors.md) 規則 3・4。`fill` で埋めればこの制限は生じない）。`provide` のまま `C.toX` をフィールド型で使うには、実装クラス `C` とそれをフィールド `c : C` に持つクラスとに分割する（後者の構造体が証明責務を `instance 引数` に取る）。
- **`deferred` を含む宣言の展開**：再帰定義と `where` に非対応（宇宙変数と暗黙引数は宣言せずに書ける）。トップレベルの `theorem`/`def` は `theorem 名前 引数 : 型 := 本体` の形に限り、修飾子・属性・宣言名の宇宙変数（`theorem f.{u}`）・型省略・パターンマッチに非対応（属性は後から `attribute [simp] 名前` で付ける）。
- **証明責務を使うだけのトップレベル宣言**：`deferred` を含まない宣言は証明責務を section 変数にして Lean の通常展開で読む（再帰・修飾子・属性・`mutual` 可）。
  - **宇宙多相の制限**：`structure`、`inductive`、`instance`、修飾子や属性の付いた宣言、およびクラスのフィールドの型では、宇宙多相の証明責務は宣言時と同じ名前の宇宙変数でしか使えない。修飾子や属性のない `def` と `theorem` では、1 つの宣言内で 2 通りの宇宙まで自由に使える（3 通り以上は `failed to synthesize` エラー）。
  - **別の `instance` に落ちる原理上の余地**：未提供の証明責務があるファイルでは証明責務を使える状態で宣言を先に読む。この読み込みが証明責務とは無関係な理由（上の宇宙多相の制限など）で失敗したとき、証明責務なしの通常展開が別の `instance` で読めてしまうと、エラーにならずそちらが使われる余地が原理上は残る。
- **`private` と予約語**：`private` の検査は証明責務の命題を調べない（公開メソッドの証明責務にだけ `private` 補助メソッドが現れても他クラスから利用可）。`deferred`、`provide`、`provided` は予約語になる。

---

## `fill`

`fill 名前 := 証明` は、クラス内で後回しにした証明（`deferred`、`implements` の法則省略、`, ..` の省略フィールド）をその位置で直接埋める仕組みである。人が読むファイルから import する証明ファイルに書き、証明ファイル側では証明を検査せず構文のまま保存し、クラス処理時に同名の `fill` があればその位置で検査して証明責務を作らない（`fill` のない穴は通常どおり証明責務になり、人が読むファイルの書き方は `provide` 時と同じ）。

- **名前**：対応する証明責務名と同じ。`fill` を書いた名前空間で修飾して照合する。外側を取り込む内部クラス `D` のメンバーは `C.D.m.…` と `C.D.Class.m.…` のどちらも可。名前のない穴 `h_1, h_2, …` はメンバー本体内の出現順に数える。
- **証明の書き方**：
  - メソッド本体と同じ書き方で書き、メンバー値は `self.x`、展開時は名前 `x`（`simp only [x]`）を使う。メンバー引数・穴を囲む `fun` の束縛変数・法則命題先頭の暗黙引数は導入済みであり、`provide` と違って束縛し直さない。
  - 本体のメンバーと `instance` は書いた位置によらず使え、穴を含むメンバーは証明が使うメンバー・`instance` の後に読む（[rules-and-errors.md](rules-and-errors.md) 規則 1・2）。
  - 名前は `fill` の位置で大域定数として解決する（証明ファイルの `open` が効く）が、クラスメンバーと同名ならメンバー優先。証明ファイルで見つからない名前（人が読むファイルで宣言した構造体等）はクラスの位置で解決する。
  - 証明ファイルはクラスより前に読むため、クラスメンバーに触れる補助補題は証明内の `have` にする（クラスに触れない補助補題と tactic マクロは証明ファイルに置ける）。人が読むファイルで定義した記法は使えず、`scoped` 記法は両ファイルで `open scoped` する。
  - Mathlib を import する証明ファイルでは、未検査による「実行されない」警告を防ぐため `set_option linter.unusedTactic false` と `set_option linter.unreachableTactic false` を書く。
- **`provide` との併用**：1 つのクラス内で `fill` と `provide` を混在できるが、1 つのメンバーの `, ..` で省いた命題フィールドは「すべて `fill` で埋める」か「どれも埋めない」かのどちらかに揃える。
- **エラーと制限**：
  - 証明失敗時は人が読むファイルの対応位置（`deferred`、`implements` 型、`..`）に `fill 名前: ` 付きでエラーを報告する。クラス名で始まる未使用の `fill`（ほかにエラーがないとき）、同名 `fill` の重複、tactic 内の無名 `deferred` に対する `h_i` 指定（`deferred 名前` を付ける）もエラーになる。
  - **使える場所**：クラスメンバーと `implements` の法則省略のみ（トップレベル `theorem`/`def` の `deferred` は `fill` があっても証明責務になる）。
  - **未報告の誤り**：クラス名で始まらない `fill`（クラス名の綴り間違い等）は未使用でも報告しない。
  - **ビルド時間**：証明は補助定義段と構造体後段で 2 度検査されるため時間がかかり（例：ある証明ファイルで 4.6 秒 → 15.6 秒）、証明ファイルを直すと人が読むファイルと下流も再ビルドされる。
  - **予約語**：`fill` は予約語になる。
