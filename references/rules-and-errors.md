# ObjectClass 規則・内部展開・エラー

本ファイルは、ObjectClass のメンバー参照規則（規則 1〜4）、生成される Lean 宣言の対応表、構文の範囲とエラーメッセージ一覧の正本である。各構文の使い方は [basics.md](basics.md)・[typeclasses.md](typeclasses.md)・[proofs.md](proofs.md) を参照。

---

## メンバーの位置と参照の規則

何がどこで使えるかは、以下の 4 つの規則から決まる。個別のファイルの記述が本節と食い違って見えるときは、本節を正とする。

### 読む順

クラス本体のメンバーは書いた順によらずに使え、ObjectClass は使われるものが先になる順（**読む順**）で読む。

| メンバー | 読む順 |
| --- | --- |
| クラスの引数 | 本体のどのメンバーよりも前 |
| フィールド（`field`、`prop`）、メソッド（`def`、`lemma`）、静的定義（`static def`、`static lemma`）、内部クラス | 書いた順。まだ読めないものは、読めるようになるまで後に回す |
| 実装 `toX`（`implements` の型ごとに 1 つ） | その型のフィールドを与え終えた直後 |
| 与え終えることのない型の実装 `toX` | 本体のどのメンバーよりも後 |

「与え終える」と「与え終えることのない型」の定義は [typeclasses.md](typeclasses.md) にある。まだ読んでいないメンバーやまだない `instance` を使うメンバーは後に回し、ほかのメンバーを読むたびに書いた順に読み直す。どの順でも読めないメンバーが残った場合は、書いた順に読んだときのエラーを報告する（綴り間違い等は書いた順と同じに出る）。書いた順のままで読めるクラスでは、読む順は書いた順と一致する。

### 規則 1〜4

- **規則 1（参照）**：メンバーは、型・本体、内部クラスのヘッダー・本体、`implements` 型のどこからでも本体のどのメンバーも使える。
  - 参照関係が輪になるとどの順でも読めずエラーになる（エラーが示す輪のどれかを他を使わずに書き直す）。
  - 書き方は場所で決まる（型内は名前だけ `x`、メソッド本体は `self.x`、内部クラス本体での外側メンバーは `C.self.x`）。
  - 名前は本体のどこにあるメンバーでもそのメンバーを指し、クラス外に同名定数があってもメンバー優先になる（外部定数は `_root_.id` や `Nat.succ` のように修飾する）。
  - `implements` の型はその実装 `toX` を作るときに読むため、`toX` より前に読んだメンバーやほかの型の実装を使える。与え終えることのない型の実装 `toX` は本体の後に作るため本体では使えない。
- **規則 2（`instance`）**：型クラスの実装 `toX` と `instance def` は、本体メンバーと内部クラスで `instance` として働き、それを使うメンバーはその `instance` の後に読む。
  - 構造体の後で決まるメソッドと外側の値を引数に取る内部クラス（規則 3）は、まず書いた位置の `instance` で読み、読めなければ本体でできたすべての `instance` を使える形で読み直す（それでも読めなければ読み直し時のエラーを報告。自己値による `instance` 循環は輪のエラーではなく `failed to synthesize` になる）。
  - クラス外に同じ型の `instance` があると、クラスの `instance` より前に読むメンバーは外の `instance` を使う。構造体より前に決まるメソッドとフィールドについて、クラスの `instance` を使えば型か値が変わる場合はエラーになる（クラスの `instance` を使うなら該当 `override` 完了後または `instance def` の後に置き、外の `instance` を使うなら明示する）。ただしクラスの `instance` 自体を作るのに使うメンバーは対象外である。
  - 構造体の後で決まるメソッドと内部クラスはこの検証を行わないため、クラス外にも同型 `instance` がある場合は書いた位置（クラスの `instance` より前なら外、後ならクラス）で使う `instance` が決まる。
  - クラス外での登録条件は [typeclasses.md](typeclasses.md) にある。
- **規則 3（構造体の前と後）**：メンバーの値は構造体 `C` より前に決まるか、後に決まるかのどちらかである。**構造体の後で決まる**のは次の 3 種で、それ以外（およびクラスの引数・フィールド）は常に前に決まる。
  1. 証明を後回しにしたメソッド（`deferred`、`, ..`）と法則を省いた実装 `toX`（証明責務の命題が `self` に依存するため。`fill` で埋めた証明は該当しない：[proofs.md](proofs.md)）。
  2. クラスの値そのもの（単独の `self`・`C.self`）またはクラスの型 `C` を使うメソッド・静的定義・内部クラス。
  3. 構造体の後で決まるメンバーを使うメソッド・静的定義・内部クラス（読む順で証明責務付き `toX` や構造体後決定の `instance def` の後にくる内部クラスは、`instance` 使用を構文から判定できないためすべて該当する）。
  - フィールドのないクラスは構造体を作らないが宣言順は同じ区別で決まり、単独の `self`・`C.self` はエラーになる（[basics.md](basics.md)）。
- **規則 4（フィールド）**：フィールドの型は構造体宣言の一部なので、構造体より前に決まるメンバーだけを使える。
  - 読む順で、法則を省いた実装 `toX` の後と、値が構造体の後で決まる `instance def` の後になるフィールドはエラーになる（規則 3 と同じく構文から `instance` 使用を判定できないため）。省いた法則をすべて `fill` で埋めた `toX` の後ならフィールドを置ける。
  - フィールドのないクラスにはこの制限がない（内部クラスのフィールド型でも外側のフィールドなしクラスの構造体後メンバーを使える）。

### 読む順の副作用と `objectclass.reorder`

- 構造体の前後の区別から生じる制限は規則 4 だけである。メソッドの型・本体、内部クラス、`implements` 型、クラス外では構造体後のメンバーも前と同じように使える（構造体後の内部クラスは外側の値を引数に取るが書き方・使い方は変わらない）。
- 構造体のフィールドは読む順に並ぶため、`⟨a, b⟩` や `C.mk a b` の引数順は書く順と変わり得る（`{ a := …, b := … }` は並びによらない）。ほか、書く順の違いにより証明責務の引数順と、型に現れる使わない `let` の増減が変わり得る（値は不変）。
- `set_option objectclass.reorder false` を付けると書いた順に読み、先行メンバーのみ参照可（後続同名は外部定数）、`implements` は並び順に生成、規則 2 の外部 `instance` 検証は行わない。

---

## 生成される Lean の宣言

| 記述 | 生成する宣言 |
| --- | --- |
| `class C:` | `structure C where ...` |
| `class C:`（フィールドのないクラス） | 構造体を作らない。メソッド・`C.toX`・`instance def` は `(self : C)` を取らず `@[reducible] def C.f {C の引数} ...` の形になる。`C.toX` と `instance def` はクラスの引数が型から決まれば `instance` 登録する。本体の `self.x` と内部クラスの `C.self.x` は `C.x` にクラスの引数を名前で渡した適用になり、内部クラスは外側の値を取らない。フィールドのない内部クラス `D` も構造体を作らず名前空間 `C.D` に宣言を作る |
| `trait C:` | `class C where ...`。メソッドと `C.toX` は `self` を `instance 引数` `[self : C]` として取る。ほかは `class C:` と同じ |
| `C` の内部の `trait D:` | 内部の `class D:` と同じ宣言。構造体（`C.D` か `C.D.Class`）を `class … where` で宣言する |
| `field x : T` / `prop x : T`（`T` は命題） | 構造体のフィールドと射影 `C.x` |
| `def f ... : T := body` | `@[reducible] def C.f (self : C) ... : T := body` と補助定義 `@[reducible] def C.f._impl (使う引数とフィールド) ... : T := body` |
| `lemma f ... : T := proof`（`T` は命題） | `theorem C.f (self : C) ... : T := proof` と `def` と同じ補助定義 |
| `static def f ... : T := body` | `@[reducible] def C.f ... : T := body`。クラス自身を使うものは構造体の後に宣言する |
| `static lemma f ... : T := proof`（`T` は命題） | `theorem C.f ... : T := proof` |
| `C` の内部の `class D:`（外側非参照） | `structure C.D where ...` とそのメソッド |
| `C` の内部の `class D:`（外側参照） | `structure C.D.Class (取り込んだ値) where ...` とそのメソッド、`def C.D (self : C) := C.D.Class ...` |
| 内部クラスの `C.self.x` | 取り込んだ引数 `x`、または外側メソッド `x` の補助定義の適用を束縛した `let` |
| `C` の内部の `class D:`（構造体後の外側メンバー使用） | 外側構造体の後に `structure C.D.Class {C の引数} («C.self» : C) where ...` とそのメソッド、`def C.D (self : C) := C.D.Class self` |
| `implements T` と `override` メンバー `f` | `@[reducible] def C.toX (self : C) : T := { f := self.f, ... }`（`T` の値が命題なら `theorem`）。本体途中でできる `toX` には補助定義も作る。`T` が型クラスなら `C.toX` を `instance` 登録する（推論不能時は省く）。証明責務付きも `instance` にする |
| `implements T` の未 `override` 命題フィールド `p` | `C.toX` 本体の `p := deferred`（証明責務 `C.toX.p`） |
| `toX` の後に読むメンバー | 型と本体に `letI inst := self.toX` を付け、`toX` を補助定義適用の `let` で束縛する |
| `instance def f 引数 : T := e` | メソッド `f` と同じ宣言。後続メンバーの型と本体に `letI inst := self.f` を付ける。登録可能なら `C.f` を `instance` 登録する |
| 内部クラスが取り込む引数を参照する外側の `instance 引数` `[T]` | `C.D.Class` の `instance 引数` `[T]` |
| `private field x : T`、`private def f ...` | ほかと同じ宣言。ほかのクラスからの参照をエラーにする |
| `C` の内部の `private class D:` | ほかと同じ内部クラス宣言。名前が `C.D` で始まる宣言への他クラス参照をエラーにする |
| `deferred`（証明責務 `o`） | 命題の証明 `out` を 1 つ持つ型クラス `o.Obligation` |
| `deferred` を含むか証明責務付き宣言を使う宣言 | 証明責務 `[o.Obligation]` を先頭の `instance 引数` にした宣言（`def` は `@[reducible] def`、`lemma` は `theorem`）。`deferred` を含む／使うメソッドの補助定義は作らない |
| `provide o := proof` | `theorem o : （o の命題） := proof` と `instance` `o.Obligation.provided` |
| `fill o := proof` | 宣言は作らない。`proof` の構文を名前 `o` で保存する |
| `fill o` のある穴（`deferred`・法則省略・`, ..`） | 穴の位置に `proof` を書いたのと同じ宣言。証明責務 `o` は作らない |

### 補助定義 `C.f._impl` の仕組み

- **基本の仕組み**：メソッドごとに本体を一度だけ持つ補助定義 `C.f._impl` を作り、直接・間接に使うクラスの引数とフィールドだけをメソッド引数より前に取る。フィールドの型がメソッドを参照するときはその型内で補助定義の適用を `let` 束縛する（例：`let Index := Packed.Index._impl self.size; Index`）。構造体宣言時点でメソッドの定める型を使え、本体を書き写さないため宣言サイズはメンバー数に比例する。
- **本体を `let` として書き写す場合**：本体がほかのメソッドを名前で参照する（`dsimp [f]` 等）か、tactic が定義を見る必要がある（`omega` 等）ときは補助定義内で対象メソッドの本体を `let` として書き写す。
- **作らない場合と引数の渡し方**：クラス自身や単独の `self` を参照する（およびそれを使う）メソッドは補助定義を作らない。補助定義と内部クラス構造体にはフィールド・クラス引数を `@x` で渡し、`∀ {a}, …` 型のフィールドも暗黙引数を補わずそのまま渡す。
- **エラー回復と `reducible`**：メソッド構文内に誤りがあるときはエラー回復した補助定義を残してエラーを一度だけ報告する（他メンバーへの肥大化を防ぐ）。誤りがメソッド構文外だけのときは補助定義を作らず本体（および参照先メソッド本体）を `let` として型に書き写す。`reducible` 属性により型照合時にも定義を展開できる。

---

## 構文の範囲とエラー

クラス本体で使える宣言は `field`、`prop`、`def`、`lemma`、`static def`、`static lemma`、内部の `class` と `trait`（`def`/`lemma` には `instance` 付与可、証明位置には `deferred` 可）である。独立した `theorem` やクラス値によらない `instance` は通常の Lean 宣言としてクラス外に置く。

### 構文上の制約

- クラスの引数は `(名前 : 型)`、`{名前 : 型}`、`[型]` を 1 つずつ書く。`(α β : Type)` のような複数同時宣言と `extends` には非対応（型クラス継承は `trait` の `implements` を使う：[typeclasses.md](typeclasses.md)）。
- `override` でないフィールド・メソッドおよび `static def`・`static lemma` には型を明記する。
- `override` を付けられるのは `field`、`prop`、`def`、`lemma`。型省略の `override lemma` は `theorem` ではなく `def` として生成し命題型を検査する。
- `self` は予約名であり、引数や `let` で同名変数を作らない。
- 型内の名前省略は `∀`・`∃`・`fun`・括弧引数で束縛した変数を区別するが、`match` や `⟨a, b⟩` パターンの束縛変数は区別しないためメンバーと同名にしない。
- 取り込んだ値の名前は、内部クラスの引数やフィールド名と重ならないようにする。
- エラーのあるクラスやフィールド型が本体 `instance` を使うクラスは 2 度読むことがあるため遅くなり得る。
- クラスの直前に doc コメント `/-- ... -/` は置けない（Lean 標準の `class` として誤解析される）。説明は `--` コメントで書く。

### エラーメッセージ一覧

| 条件 | エラーメッセージ |
| --- | --- |
| `override` でないメンバーの型がない | `Specify the type of '名前'` |
| `override` メンバーが `implements` のどの型のフィールドでもない | `'名前' is not a field of any class in implements` |
| `override` メンバーが `implements` の 2 つ以上の型のフィールドである | `'名前' is a field of more than one class in implements` |
| 型省略 `override` フィールドの型が他フィールドに依存する | `The type of '名前' depends on other fields of the implemented class; specify it here` |
| `implements` の型が構造体でない | `'型' in implements is not a structure` |
| `static def` に `override` を付けた | `A static def cannot be override` |
| 命題型メンバーを `field`・`def`・`static def` で宣言した | `The type of '名前' is a proposition; declare it with 'prop' instead of 'field'`（`def` は `lemma`、`static def` は `static lemma`） |
| 非命題型メンバーを `prop` で宣言した | `The type of '名前' is not a proposition; declare it with 'field' instead of 'prop'` |
| 非命題型メンバーを `lemma` で宣言した | Lean の `type of theorem '名前' is not a proposition` |
| 同じ修飾子を重ねた | `Duplicate modifier 'private'` / `'override'` / `'instance'` |
| `C.self.x` の `x` が外側のメンバーでない | `'C.self.x' does not refer to a preceding member of the outer class 'C'` |
| フィールドのないクラスで単独の `self`・`C.self` を使った | `self は使えない：フィールドのないクラスは値をもたない（メンバーは self.x と書く）`（`C.self` は置換） |
| `deferred` を命題でない位置に書いた | `deferred は証明の位置にだけ書ける。期待される型：…` |
| `deferred` を書けない場所（フィールド型、`example` 等）に書いた | `deferred は、クラスのメンバー（…）か、トップレベルの theorem と def の中でだけ書ける。フィールドの型では使えない` |
| フィールド型が構造体後決定メソッドを使う | `フィールド … の型は、メンバー … を使えない。…` |
| フィールド型がクラス自身を使う `static def` を使う | `フィールド … の型は、クラス自身を使う static def を使えない（…）` |
| 与え終えることのない型の実装 `toX` を本体で使った | `実装 … は、ここではまだ使えない。…` |
| メンバーの参照関係が輪になった | `メンバーが互いを待っていて、どの順でも読めない（…）。…` |
| 外部同型 `instance` のある型で、クラス `instance` 前に読むメンバーが結果を変える | `メンバー … は、クラスの instance … より前に読むので、…` |
| 読む順で法則省略 `toX`（証明責務付き）の後にフィールドがくる | `フィールド … は、法則を省いた実装 … の後には置けない（…）` |
| 読む順で構造体後決定 `instance def` の後にフィールドがくる | `フィールド … は、instance def … の後には置けない（…）` |
| `instance` を `field`・`prop`・`static def` に付けた | `instance は、def と lemma にだけ付けられる（…）` |
| `instance` と `override` を同時に付けた | `instance と override は、同時には付けられない（…）` |
| `instance def` の型が型クラスでない | `instance def … の型は、型クラスでなければならない` |
| `instance def` に暗黙引数 `{x : T}` を書いた | `instance def の引数は、(x : T) か [T] の形で書く（…）` |
| 外側の値を引数に取る内部クラスを外側フィールド型で使った | `内部クラス … は、フィールドの型では使えない（…）` |
| クラスメンバーの構造体値で `..` 省略フィールドが命題でない | `` `..` で省略したフィールド … が決まらない（省略できるのは命題のフィールドだけ） `` |
| 1 宣言内に同名で命題が違う証明責務がある | `同じ名前の証明責務が二つある：…` |
| `provide` の証明責務名が見つからない | `証明責務 … は見つからない` |
| `provide` 命題が未提供の証明責務を使う | `証明責務 … の命題は … を使うので、先に provide … を書く` |
| `provided` 宣言に未提供の証明責務がある | `証明責務 … がまだ与えられていない（provide … := … と書く）` |
| 宇宙多相の証明責務を引き継げない宇宙で使った | Lean の `failed to synthesize instance of type class … .Obligation` |
| `deferred` を修飾子・属性付きトップレベル `theorem`/`def` に書いた | `deferred を含むトップレベルの theorem と def は、…の形で書く（…）` |
| `fill` の証明がその位置の命題を示さない | `fill （名前）: （Lean のエラー）` |
| クラス名で始まる `fill` がどの穴にも使われなかった | `fill … は、クラス … のどの証明の穴にも使われなかった（…）` |
| 同じ名前の `fill` が 2 つある | `fill … は、すでにある` |
| 1 メンバーの `, ..` 省略命題フィールドの一部にだけ `fill` がある | `` `..` で省いた命題のフィールドに fill がない：…。… `` |
| tactic 内の無名 `deferred` に `h_i` 名の `fill` がある | `名前のない deferred が tactic の中にあるので、…` |
