# lean-scala-classes

ObjectClass is a Lean 4 syntax extension (`import ObjectClass`) for writing mathematical structures in the style of Scala classes and traits.
The data, conditions, operations and facts of a structure are written together in one `class` or `trait` body, where members refer to each other through `self`.
The extension elaborates this body into ordinary Lean declarations: a `structure` (a Lean `class` for a `trait`) and `def`s and `theorem`s in its namespace.

```lean
import ObjectClass

trait Semi (X : Type):
  field mul : X → X → X
  prop assoc : ∀ a b c : X, mul (mul a b) c = mul a (mul b c)
  def square (x : X) : X := self.mul x x

class Box (α : Type) implements Semi α:
  field base : α
  override def mul (x _ : α) : α := x
```

Here `Semi` becomes the Lean class `Semi X` with the fields `mul` and `assoc`, together with `Semi.square : {X : Type} → [Semi X] → X → X`.
`Box` becomes the structure `Box α` with the single field `base`, and implements `Semi α` by overriding `mul`.

## Members

A class body consists of members, each introduced by a keyword.

| Keyword | Meaning | Generated as |
| --- | --- | --- |
| `field` | data of the structure | a structure field |
| `prop` | a condition the data must satisfy | a structure field |
| `def` | a type or operation determined by the data | a `def` taking `self` |
| `lemma` | a fact derived from the conditions | a `theorem` taking `self` |

Only `field` and `prop` are supplied when a value is constructed.
The body may also contain inner classes, `static` members that do not take `self`, `implements` and `override` for traits, and `deferred` proofs that are supplied later with `provide` or `fill`.

## Installation

Add the package to the `lakefile.toml` of your project.
`rev` may be a branch, a tag or a commit hash; a commit hash fixes the version.

```toml
[[require]]
name = "objectclass"
git = "https://github.com/NakamuraTakumu/lean-scala-classes"
rev = "main"
```

Then run `lake update objectclass` and write `import ObjectClass` in your files.
The library itself depends only on Lean core; the package requires Mathlib for its tests. It is tested with `leanprover/lean4:v4.35.0`.

## Repository layout

- `lean/` contains the library (`ObjectClass.lean`, `ObjectClass/`) and its tests (`ObjectClassTests.lean`, `ObjectClassTests/`).
- `scripts/conformance.py` checks the reference rules for every combination of member kind, referring position and context.
- `SKILL.md` and `references/` are a guide to the syntax and the writing style, written in Japanese for the coding agent Claude Code.

## Tests

- `lake build` builds the library.
- `lake build ObjectClassTests` builds the test suite, which uses Mathlib.
- `lake env python3 scripts/conformance.py <output-dir>` runs the conformance table.

## License

Apache License 2.0. See [LICENSE](LICENSE).
