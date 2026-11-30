---
name: objectclass
description: Lean 4 の構文拡張 ObjectClass（`import ObjectClass`）の設計・書き方方針、導入手順、構文リファレンス、実装ソースをまとめたスキル。ObjectClass を使って Lean で数学的構造や仕様を執筆・推敲・レビューするとき、Lean プロジェクトへ ObjectClass を導入するとき、またはユーザーが ObjectClass に言及したときに使用する。
---

# ObjectClass の書き方の方針

本ファイルは、ObjectClass（`import ObjectClass`）でクラスを設計・執筆するときの方針と運用をまとめる。構文の早見表と詳細リファレンスの入口は [references/syntax.md](references/syntax.md) にあり、トピック別に [basics.md](references/basics.md)（基本構文）、[typeclasses.md](references/typeclasses.md)（型クラスと可視性）、[proofs.md](references/proofs.md)（証明の分離）、[rules-and-errors.md](references/rules-and-errors.md)（規則 1〜4・内部展開・エラー）へ分けている。構文の詳細に迷うときは該当ファイルだけを確認する。

本ファイルは次の4部で構成する。

- **I. プロジェクトへの導入と構文の全体像**：`lakefile.toml` の設定、最小限の import 方針、全機能を通した最小例
- **II. 設計と書き方の方針**：`class` / `trait`、分割と入れ子、記号と条件、証明の分離、型クラス実装と `private`
- **III. 例外と優先順位**：制約により方針どおり書けない場合の対処と、方針どうしがぶつかるときの優先順位
- **IV. 構文の保守と検証**：ObjectClass の構文実装そのものを変更するときにだけ使うテスト・適合表の手順

ここに示す方針は目安であり、Lean や ObjectClass の制約で書けない場合や方針どうしがぶつかる場合がある。満たせないときは、理由をコードのコメントまたは報告に示したうえで外してよい（対処法は III 節にまとめる）。

---

## I. プロジェクトへの導入と構文の全体像

構文の実装は [lean/ObjectClass.lean](lean/ObjectClass.lean) と [lean/ObjectClass/](lean/ObjectClass/) 配下のモジュールにあり、依存は `import Lean` のみである。このフォルダを正本とし、各プロジェクトへはコピーせず参照する。

使うプロジェクトの `lakefile.toml` に次を追加し、利用ファイルで `import ObjectClass` と書く。このマシンでの絶対パスと、ObjectClass を使っているプロジェクトの一覧は、[local.md](local.md)（git の管理外）にある。

```toml
[[lean_lib]]
name = "ObjectClass"
srcDir = "<このフォルダの絶対パス>/lean"
roots = ["ObjectClass"]
```

- **生成物の配置**：ビルド成果物は利用側プロジェクトの `.lake` に作られる。このスキルフォルダには生成物を置かない。
- **最小限の import**：Lean はモジュールをビルドするたびに依存する `.olean` をすべて読み込むため、import 数の増加がそのまま固定費になる（Mathlib の圏論を含むと 1 モジュールあたり約 2.6 秒）。`import Mathlib` は避け、必要な定義を含むモジュールだけを import する。ファイル分割も分割数に応じて固定費が増える点に留意する。

### 構文の全体像（最小例）

次の 1 例に主要構文（`trait`、`class`、クラスの引数、`implements`、`override`、法則省略、`field`、`prop`、`def`、`lemma`、`static def`、`instance def`、`private`、内部クラスと `C.self.x`・パス依存型、`deferred`、`provide`）をすべて含めている。通常の執筆は本例と II 節の方針だけで進め、細かい制限やエラーが出たときにだけ `references/` 配下の該当ファイルを開く。

```lean
import ObjectClass

trait Semi (X : Type):
  field mul : X → X → X
  prop assoc : ∀ a b c : X, mul (mul a b) c = mul a (mul b c)
  def square (x : X) : X := self.mul x x

class Box (α : Type) implements Semi α:
  field base : α
  override def mul (x _ : α) : α := x
  -- 法則 assoc を省くと証明責務 Box.toSemi.assoc になる
  private def step (x : α) : α := self.mul x self.base
  static def mkId (x : α) : α := x
  instance def inh : Inhabited α := ⟨self.base⟩
  def doubled : α := Semi.square self.base
  lemma base_eq : step base = mul base base := deferred

  class Entry:
    field val : α
    def bumped : α := Box.self.step self.val

-- 別ファイル（X-p.lean）で与える証明（X-fill.lean で先に埋める場合は fill Box.base_eq.proof := rfl）
provide Box.toSemi.assoc := fun _ _ _ _ => rfl
provide Box.base_eq.proof := fun _ => rfl

example (b : Box Nat) (e : b.Entry) : Nat := e.bumped
```

---

## II. 設計と書き方の方針

設計・執筆の方針は、クラスの枠組みから細部の書き方へと次の5節に分ける。

1. **`class` と `trait` の使い分け**：仕様・構成・データの切り分けと `instance` の扱い
2. **クラスの分割と入れ子**：代数構造ごとの単位設計とパス依存型
3. **記号・名前・数学の文としての条件**：原典記号への追従と読みやすい述語表現
4. **人が読むファイルと証明の分離**：`provide` と `fill` の使い分け
5. **型クラスの実装と `private`**：`override` を軸にした構成と公開範囲の絞り込み

---

### 1. `class` と `trait` の使い分け

数学的な構造は、読み手の読みやすさを優先し、Lean 標準の `structure` や `namespace` と `variable` の組ではなく、ObjectClass の `class` / `trait` 構文で書く。

- **メンバーの役割分担**：構造のデータは `field`、そこから定まる型や操作は `def`、条件となる命題は `prop`、導ける事実は `lemma` で書く（Agda の record にメソッドを持たせる感覚）。補助の構造体や定義はクラス外に散らさず、そのデータを持つクラスか内部クラスの適切な場所に置き、不要な宣言は削る。
- **Scala に倣った `trait` と `class` の使い分け**：
  - **`trait`（抽象的な仕様）**：ほかのクラスが `implements` で実装することを前提に、抽象メンバー（`field`）と法則（`prop`）を持つ。Scala 3 の型クラスと同じく Lean の型クラスになる（例：ある種の圏の公理系）。
  - **`class`（具体的な構成・レコード）**：メンバーをすべて定め、それ自体はほかのクラスに実装されない。データを持つ値（レコード）も `class` で書く（例：特定の圏の構成）。
- **引数とフィールドの切り分け**（詳細は [references/basics.md](references/basics.md)「クラスの引数」「フィールドのないクラス」）：
  - **構成**（与えたものですべて決まるもの。特定の圏の構成など）：与えるものをすべて引数にし、フィールドを持たない（値を持たない「フィールドのないクラス」になる）。
  - **データ**（射、図式の錐など）：添字（射の端点、錐の図式など）を引数にし、中身をフィールドにする。
  - **束ねた構造**（台ごと取り替える圏、グラフなど）：台もフィールドにする。
- **`implements` と `instance` 登録**：構成が仕様を満たすことは `class` ヘッダーの `implements` で表す。
  - 値を持つクラスで実装型にクラスの値が含まれないときは、Scala の `given` にあたる 1 行の `instance` 宣言（`instance : Category X := C.toCategory {}` など）をクラスの後に置く。
  - フィールドのないクラスでは `self` を取らず自動で登録されるため、この宣言は不要である。ただし大域 `instance` が既存の型（`Nat` など）の既存 `instance` を上書きしてしまうため、既存の型の上の型クラスは値を持つクラスで実装する（詳細は [references/basics.md](references/basics.md)「フィールドのないクラス」）。
  - 型クラスを継承する型クラスの書き方は III.1 節にまとめる。

---

### 2. クラスの分割と入れ子

クラスの粒度は数学的な代数構造に揃え、依存する構造は入れ子（Scala の内部クラスとパス依存型に相当）で表現する。

- **1 クラス 1 代数構造**：各クラスは関係・圏・関手のような一つの抽象代数を表す。単なる節分けでクラスを分割せず、代数的な妥当性を保ったまま分け、フィールドとクラスの数を増やしすぎない。
- **必須要素のみを置く**：クラス名が表す構造に必須の構成要素（圏なら対象・射・恒等射・合成とその法則）だけを持たせる。仕様には要件を形式化したものだけを置き、要件を満たすための仕掛けは構成側に置く。
- **入れ子を積極的に使う**：ある構造に依存する構造はトップレベルに並べず、その構造の内部クラスとして書く（例：グラフの射はグラフの中に、射の候補とその選択は射のクラスの中に置く）。対象に求める性質は、その対象のクラスに書く。内部クラスから外側のメンバーを名前で参照し、`g.Edge` のようにパス依存型として使う（構文は [references/basics.md](references/basics.md)「外側のメンバーの参照」）。

---

### 3. 記号・名前・数学の文としての条件

人が読むファイルは、手間がかかっても原典（論文や教科書）の記号と数学の文に近い形で読めるようにする。

#### 記号と名前

- **事前の記号一覧**：形式化を始める前に原典の記号（型、値、演算、生成元、図式のセルなど）を一覧にし、「原典の記号で書くもの」「検索できる英語の宣言名で書くもの」「Lean の都合だけで要るもの」に分類してから実装する。
- **原典への追従**：局所変数の記号、添字の順、合成の順、図式の向きを原典に合わせ、原典との対応をモジュールの doc comment に記す。
- **Unicode 記号と `scoped notation`**：原典の記号を直接表し Lean で曖昧にならないときに Unicode 記号（`∘`、`⊗`、`ᵒᵖ` など）を使う。新しく定める記号は衝突を避けるため `scoped notation` とし、クラス本体には置けないのでクラスの後に書く。記号の意味と有効化方法（`open … in` など）はモジュール doc comment の `## Notation` 節を正本とする。
- **検索可能な英語名と一貫性**：公開宣言とフィールドの名前は検索でき意味の明らかな英語にし、記号は notation で載せる（記号だけでは読めない場合に英語名で読める道を残す）。採用した記号はモジュールの型・変数・本体・コメントすべてで一貫して使い、英語名が残るのは定義位置・名前空間修飾・理由をコメントに書いた箇所に限る。
- **既存記法と命名規則**：Mathlib に同じ構造と記法があれば自前の代用品を作らず再利用し、記号追加時は Mathlib の [Library Style Guidelines](https://leanprover-community.github.io/contribute/style.html) を確認する。高次データを思わせる添字・接尾辞はその意味のときだけ使い、自分で付ける名前は数学用語と役割に合わせる（補題・仮定は字面ではなく役割で命名し、well-definedness や関手性などには `well_defined`、`preserves` 等の語を使う）。型の中では `self.` を省略する。

#### 条件の書き方

- **数学の文として読める述語を使う**：条件の中に組の成分（`A.1`、`A.2`）や種類ごとの引き当て（`homs A.1 B.1`）を書かず、対象を引数に取る述語や関数（`Candidate A B`、`Represents f φ`、`Denotes A x p` など）を用意して書く。要件の言葉（例：「連続」）も `Continuous f` のような述語で書き、型の並びのような道具を条件に出さない。
- **定義の置き場所**：述語の中身の定義はデータを持つクラス（例：射の定義）に置き、使う側のクラスにはそれを引く 1 行の別名だけを `private` な補助メソッドとして置く。
- **定義上の一致の確認**：条件を書き換えたら、`example : 元の条件 := 新しい条件` が通り元の条件と定義上一致することを確認する。

---

### 4. 人が読むファイルと証明の分離

人が読むファイル（問い＝型）には証明を書かず、答え（項：証明や構成のデータ）を別ファイルへ分離する。証明ファイルは AI が書くため、人が読むファイルの読みやすさを優先して証明ファイル側が冗長になってよい。

- **人が読むファイルの書き方**：証明の位置はすべて `deferred` にし、型クラスの法則は `override` を省き、構造体の値の証明フィールドは末尾の `, ..` で省く（省いた箇所も証明責務になる。構文は [references/proofs.md](references/proofs.md)「証明の後回し（`deferred` と `provide`）」）。
- **基本は `provide`（`X-p.lean`）で与える**：
  - `X.lean` に対する証明を `X-p.lean` に `provide 証明責務 := 証明` で書き、lake では `import Dir.«X-p»` で読み込む。
  - 証明を与えた後は `instance` 解決で自動的に埋まるため宣言をそのまま使える。証明を与える前でも下流ファイルはそのまま使え、使った宣言が証明責務を自動で引き継ぐ（`#check` の表示は長くなるが、書く側は何もしなくてよい）。
  - 速度面では、人が読むファイルから証明が抜けるぶん単体ビルドは速くなる（例：DifferentiableCategory で元 5.3 秒 → 人が読むファイル 3.1 秒、証明ファイル 4.3 秒。合計はモジュール 1 つ分の固定費だけ増える）。
- **例外的に `fill`（`X-fill.lean`）を使う場面**：次のいずれかに該当するときだけ、`provide` の代わりに `fill` を使う（構文と制限は [references/proofs.md](references/proofs.md)「`fill`」）。
  1. 証明を後回しにしたメンバーを、後のフィールドの型で使いたいとき
  2. 法則を省いた実装 `C.toX` の後にフィールドを置きたいとき
  3. 宣言の型に証明責務の引数を出したくないとき
  - `fill` は `X-fill.lean` に書き、`X.lean` から `import Dir.«X-fill»` で読み込む（`provide` と import の向きが逆）。人が読むファイルの書き方は変わらないが、`fill` の証明は 2 度検査され、証明を直すと人が読むファイルも再ビルドされるため `provide` より時間がかかる。
  - なお `provide` のまま `C.toX` をフィールドの型で使いたい場合は、実装するクラス `C` と、その値をフィールド `c : C` に持つクラスとに分割して書く。

---

### 5. 型クラスの実装と `private`

型クラスの実装はクラス本体の中心に据え、外部へ見せるインターフェースは最小限に絞る。

- **`implements` と `override` を正本にする**：`Category` などの型クラスは `implements` と `override` で実装し、クラス外に別の `instance` 本体を作らない（`instance` 宣言は II.1 節の 1 行だけにする）。`override` するメンバーは型クラスに合わせる後付けとして末尾にまとめず、クラスの骨組み（正本）として配置し、各メンバーに必要なフィールドを直前に並べる（例：圏なら射・恒等射・合成の `override` を骨組みにする）。名前は型クラスのフィールド名に一致させる。
- **実装 `toX` と依存構造**：実装 `toX` はクラス内のメンバーとして値・`instance` の両方で使え、実装した構造に依存する構造（関手に対するモノイダル構造など）は内部クラスとして `implements toX.…` で書く。
- **読みやすい順序と注意点**：メンバーは書いた順によらず使えるため、読み手に分かりやすい順に並べる。ただしクラス外にも同じ型の `instance` がある場合は、その `instance` を使うメンバーを該当 `override` の後に置く（構造体の値を `⟨a, b⟩` で作るときの並びは「読む順」になる。詳細は [references/rules-and-errors.md](references/rules-and-errors.md)「メンバーの位置と参照の規則」）。
- **公開範囲の最小化（`private`）**：公開するフィールドとメソッドはクラスの役割を最もよく表す最小限に一本化し、外部に見せる必要のないメンバー・補助メソッド・内部クラスは `private` にする。クラス間の依存は極力減らすが、依存を減らす目的で公開の補助メソッドを追加してはならない。

---

## III. 例外と優先順位

### 1. 制約により方針どおり書けない場合

Lean と ObjectClass の制約上、次の6点については II 節の方針をそのまま適用できない（仕様の詳細は [references/syntax.md](references/syntax.md) 配下の各ファイルを参照）。

- **継承する型クラス**：ObjectClass に `extends` はない。型クラスを継承する型クラス（例：`FiniteShape J extends Category J`）は、（1）`trait` で親を `implements` して親フィールドを `override` し直す、（2）`trait` で親を `instance` 引数 `[Category J]` に取る、（3）親フィールドが多く並べ直せないときは Lean 標準の `class … extends … where` を使う、のいずれかで書く（[references/typeclasses.md](references/typeclasses.md)「`trait`」）。
- **`instance def` と外置き宣言**：クラスの値から作るが `implements` で実装できない型クラスには `instance def` を使う（[references/typeclasses.md](references/typeclasses.md)「`instance def`」）。クラスの値によらない `instance`（基礎の圏の登録など）はクラス外に置く。定理は `lemma` としてクラス本体に書ける。
- **フィールドの型で使えないメンバー**：構造体の後で決まるメンバー（証明を後回しにしたメソッド、法則を省いた実装 `toX`、単独の `self` や `C.self` を使うメソッド・内部クラス）はフィールドの型で使えず、法則を省いた実装の後にはフィールドを置けない。フィールドはデータフィールドを与え終える前に置くか、`fill` またはクラス分割で対処する（[references/rules-and-errors.md](references/rules-and-errors.md) 規則 3・4）。
- **`self.` を省略できない場所**：メソッドの本体、`match` や `⟨a, b⟩` のパターンで同名変数を束縛した型、内側と外側に同名メンバーがあり外側を指したいときは、`self.x` や `C.self.x` と明記する。
- **`private` の効く範囲**：`private` は ObjectClass のクラス間でのみ検査され、素の Lean コード（証明や構成のファイル）からは参照できる。
- **型クラスが決める名前**：`override` するメンバー名は Mathlib の型クラス側のフィールド名（`Hom`、`comp`、`map_injective` など）に従うため自由に選べない。

---

### 2. 方針がぶつかるときの優先順位

II 節の方針どうしが衝突したときは、次の基準で判断する。

- **1 クラス 1 代数構造 vs クラス数の抑制**：代数的に妥当な分け方のうちクラス数が少ない方を選ぶ。代数的な意味のない単なる節分けでクラスを増やさない。
- **必須要素のみ vs 要件固有のデータ**：要件に必要でも標準的な代数構造に属さないデータ（学習可能性や損失など）は、圏などのクラスに混ぜず、それが形式化する概念（例：射の表し方）のクラスにまとめてその概念名を付ける。
- **数学に合わせた命名 vs 型クラスが決める名前**：`override` するメンバーは型クラスの名前に従い、それ以外は数学の用語に合わせる。
- **全体の優先順位**：迷ったときは次の順で優先する。
  1. 要件を正しく形式化すること
  2. Lean と ObjectClass で書けること
  3. 代数的な妥当性
  4. 読みやすさ（数の少なさ、命名、省略）

---

## IV. 構文の保守と検証（構文実装を変更するときのみ）

通常の Lean コード執筆時には参照不要である。ObjectClass 自身の構文実装や Lean の toolchain を変更したときは、次の手順ですべての検証を通す。

1. **テストのビルド**：動作確認済み toolchain は `leanprover/lean4:v4.35.0`。構文実装は Lean のメタプログラミング API に依存するため、Lean を上げたらまず [lean/ObjectClassTests.lean](lean/ObjectClassTests.lean) を通す。テストは Mathlib の圏論を使うため、Mathlib を require するプロジェクトに同じ `srcDir` と `roots = ["ObjectClassTests"]` の `lean_lib` を追加してビルドする（このフォルダの `lakefile.toml` には `ObjectClassTests` を定義してあるので、`lake build ObjectClassTests` でもビルドできる）。
2. **適合表（[scripts/conformance.py](scripts/conformance.py)）の 4 通り実行**：
   - ObjectClass をビルドしたプロジェクトのフォルダで `lake env python3 <このフォルダ>/scripts/conformance.py <出力フォルダ>` を実行する。
   - `--trait` と `--forced` の有無の **4 通りすべて**を通す（1 回につき約 5 分）。
   - 検証内訳：`class` ではメンバー種別（25 通り）× 使用場所（14 通り）× 文脈（3 通り）のうち意味のある 1017 通り＋本体途中でできる `instance` を先行メンバーが使う 4 通り＋外側をフィールドのないクラスにした 288 通り＋その文脈での先行 `instance` 使用 3 通りの計 **1312 通り**を規則からの期待と比較する（通らないのは規則 4 のエラー 49 通りと、フィールドのないクラスでの単独 `self`/`C.self` 24 通りのみ）。`--trait` ではクラス外で `instance` から名前呼びする場所が加わりフィールドのないクラス文脈が除かれて **1069 通り**になる。
   - 規則に合わない振る舞いを見つけたら個別回避せず、規則または実装を修正したうえで、そのケースを適合表へ追加する。
3. **利用プロジェクトの再ビルド**：現在 ObjectClass を使用しているプロジェクト（[local.md](local.md) の一覧）をすべてビルドし直す。
