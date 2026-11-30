# ObjectClass 構文リファレンス

`ObjectClass` は、データとそれに依存する型・操作・証明を 1 つのクラス本体に書くための Lean 4 構文拡張（`import ObjectClass`）である。生成する宣言は通常の `structure`（`trait` では `class`）と名前空間内の `def`・`theorem` であり、Lean 標準の型クラスも従来どおり `class 名前 where` と書ける。

クラスを設計・執筆するときの方針と導入手順は [SKILL.md](../SKILL.md) にある。

## 詳細リファレンス（トピック別）

調べたい内容に応じて、次の 4 ファイルを参照する。

| ファイル | 扱う内容 |
| --- | --- |
| [basics.md](basics.md) | フィールドとメソッド、クラスの引数、内部クラスと `static def`、外側のメンバーの参照、フィールドのないクラス |
| [typeclasses.md](typeclasses.md) | `implements` と `override`、`instance def`、`trait`、`private` |
| [proofs.md](proofs.md) | 証明の後回し（`deferred` と `provide`）、`fill` |
| [rules-and-errors.md](rules-and-errors.md) | メンバーの位置と参照の規則（規則 1〜4）、生成される Lean の宣言、構文の範囲とエラー |

## キーワード早見表

| キーワード | 役割 | 詳細 |
| --- | --- | --- |
| `class 名前:` / `trait 名前:` | 構造体ベースのクラス／型クラス（`trait`）を定義 | [basics.md](basics.md) / [typeclasses.md](typeclasses.md) |
| `field` / `prop` | データフィールド／命題（条件）フィールド | [basics.md](basics.md) |
| `def` / `lemma` | メソッド（`self` 付き）／命題の補題（`theorem` 生成） | [basics.md](basics.md) |
| `static def` / `static lemma` | `self` を取らない静的定義・補題 | [basics.md](basics.md) |
| `implements` / `override` | 型クラス（または構造体）の実装とフィールドの上書き | [typeclasses.md](typeclasses.md) |
| `instance def` / `instance lemma` | 本体・内部クラス（および条件を満たせば外部）で働く `instance` メソッド | [typeclasses.md](typeclasses.md) |
| `private` | クラス本体と内部クラスからのみ参照可能に制限 | [typeclasses.md](typeclasses.md) |
| `deferred` / `provide` / `fill` | 証明の後回し（証明責務化）と別ファイルからの付与／その場埋め込み | [proofs.md](proofs.md) |

## 実装とテスト

- 構文の実装：[lean/ObjectClass.lean](../lean/ObjectClass.lean)（[lean/ObjectClass/](../lean/ObjectClass/)）
- 使用例の検査：[lean/ObjectClassTests.lean](../lean/ObjectClassTests.lean)、[lean/ObjectClassTests/Fills.lean](../lean/ObjectClassTests/Fills.lean)
- プロジェクトへの導入、書き方の方針、テスト・適合表の通し方：[SKILL.md](../SKILL.md)
