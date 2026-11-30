# lean-scala-classes

ObjectClass is a Lean 4 syntax extension (`import ObjectClass`) for writing mathematical structures in the style of Scala classes and traits.
The data, conditions, operations and facts of a structure are written together in one `class` or `trait` body, where members refer to each other through `self`.
The extension elaborates this body into ordinary Lean declarations: a `structure` (a Lean `class` for a `trait`) and `def`s and `theorem`s in its namespace.

## Before and after

An automaton has states, symbols and a transition function.
A run of the automaton has a start state and an input word, and a position in the run says how many symbols have been read.
The state at a position is the result of reading the symbols up to that position.
The run's facts include an invariant: if the start state satisfies a property `Inv` and every transition preserves it, then the state at every position satisfies `Inv`.

With ObjectClass, runs and positions are inner classes, and the file that states the definitions contains no proofs.
The file `Automaton.lean` reads:

```lean
import ObjectClass
import «Automaton-fill»

class Automaton:
  field State : Type
  field Symbol : Type
  field step : State → Symbol → State

  class Run:
    field start : State
    field input : List Symbol

    class Position:
      field index : Nat
      prop index_le : index ≤ input.length
      def state : State := (Run.self.input.take self.index).foldl Automaton.self.step Run.self.start
      lemma invariant (Inv : State → Prop) (h₀ : Inv start)
          (h : ∀ s a, Inv s → Inv (step s a)) : Inv state := deferred

    def final : State := self.input.foldl Automaton.self.step self.start
    def first : Position := { index := 0, .. }
    def last : Position := { index := self.input.length, .. }
    def next (p : Position) (h : p.index < input.length) : Position := { index := p.index + 1, .. }
    lemma first_state : first.state = start := deferred
    lemma last_state : last.state = final := deferred
    lemma next_state (p : Position) (h : p.index < input.length) :
        (next p h).state = step p.state input[p.index] := deferred
```

The trailing `..` in `first`, `last` and `next` leaves the condition `index_le` of a position to be proved later, and `deferred` does the same for the lemmas.
The proofs go in a separate file `Automaton-fill.lean`, which `Automaton.lean` imports:

```lean
import ObjectClass

fill Automaton.Run.Position.invariant.proof := by
  unfold state
  suffices ∀ (l : List Automaton.self.Symbol) (s : Automaton.self.State), Inv s →
      Inv (l.foldl Automaton.self.step s) from this _ _ h₀
  intro l
  induction l with
  | nil => exact fun _ h => h
  | cons a l ih => exact fun s hs => ih _ (h s a hs)
fill Automaton.Run.first.index_le := Nat.zero_le _
fill Automaton.Run.last.index_le := Nat.le_refl _
fill Automaton.Run.next.index_le := h
fill Automaton.Run.first_state.proof := rfl
fill Automaton.Run.last_state.proof := by
  show (self.input.take self.input.length).foldl Automaton.self.step self.start = _
  simp [final]
fill Automaton.Run.next_state.proof := by
  show (self.input.take (p.index + 1)).foldl Automaton.self.step self.start = _
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem h]
  rfl
```

Each `fill` is checked at the place of the omitted proof, so the proof can use `self`, `p` and `h` from that place without binding them again.

The same definitions and facts in plain Lean:

```lean
structure Automaton where
  State : Type
  Symbol : Type
  step : State → Symbol → State

structure Automaton.Run (A : Automaton) where
  start : A.State
  input : List A.Symbol

structure Automaton.Run.Position {A : Automaton} (r : A.Run) where
  index : Nat
  index_le : index ≤ r.input.length

namespace Automaton.Run

variable {A : Automaton} (r : A.Run)

def final : A.State := r.input.foldl A.step r.start

def Position.state {r : A.Run} (p : r.Position) : A.State :=
  (r.input.take p.index).foldl A.step r.start

theorem Position.invariant {r : A.Run} (p : r.Position) (Inv : A.State → Prop)
    (h₀ : Inv r.start) (h : ∀ s a, Inv s → Inv (A.step s a)) : Inv p.state := by
  unfold Position.state
  suffices ∀ (l : List A.Symbol) (s : A.State), Inv s → Inv (l.foldl A.step s) from
    this _ _ h₀
  intro l
  induction l with
  | nil => exact fun _ h => h
  | cons a l ih => exact fun s hs => ih _ (h s a hs)

def first : r.Position := { index := 0, index_le := Nat.zero_le _ }

def last : r.Position := { index := r.input.length, index_le := Nat.le_refl _ }

def next (p : r.Position) (h : p.index < r.input.length) : r.Position :=
  { index := p.index + 1, index_le := h }

theorem first_state : (r.first).state = r.start := by
  simp [Position.state, first]

theorem last_state : (r.last).state = r.final := by
  simp [Position.state, last, final]

theorem next_state (p : r.Position) (h : p.index < r.input.length) :
    (r.next p h).state = A.step p.state r.input[p.index] := by
  simp only [Position.state, next]
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem h]
  rfl

end Automaton.Run
```

Both versions accept the same uses, such as `r.first_state`, `r.next_state p h` and `p.invariant Inv h₀ h`.
The comparison shows two things.

- **Nested classes**: plain Lean passes the enclosing values to every level (`{A : Automaton} (r : A.Run)`) and writes `A.State`, `A.step` and `r.input`; in ObjectClass, the types refer to `State`, `step` and `input` by name.
- **Omitted proofs**: in plain Lean, the seven-line induction and the other proofs sit between the definitions; in ObjectClass, the definitions and the statements of the facts read without interruption, and the proofs live in their own file.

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

## Traits

A `trait` becomes a Lean `class`, and another class can implement it:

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
