import ObjectClass
import Mathlib.CategoryTheory.Limits.Shapes.Images
import ObjectClassTests.Fills

namespace ObjectClassTests

-- メソッドが定める型を、後続のフィールドとメソッドで使う。
class Packed:
  field size : Nat
  def Index : Type := Fin self.size
  def width : Nat := self.size + 1
  field selected : self.Index
  def shifted (i : self.Index) : Nat := i.val + self.width
  prop selectedCorrect : self.selected.val = 0

-- クラスの外の通常の def と、ドットによる呼び出し。
def packed : Packed :=
  { size := 3, selected := ⟨0, by decide⟩, selectedCorrect := rfl }

example : packed.shifted ⟨2, by decide⟩ = 6 := rfl
example (p : Packed) : p.Index = Fin p.size := rfl

-- コンストラクタの引数は三つの field だけ。メソッドは保存されない。
example : Packed.mk 3 ⟨0, by decide⟩ rfl = packed := rfl

-- 入れ子の型を外側のフィールドで使い、内側のメソッドも呼び出せる。
class Family:
  class Entry:
    field size : Nat
    def Index : Type := Fin self.size

  class Pool:
    class Item:
      field value : Nat
    field items : List Item
    def count : Nat := self.items.length

  field entry : Entry
  field selected : self.entry.Index
  field pool : Pool
  def count : Nat := self.pool.count

def family : Family :=
  { entry := { size := 2 }
    selected := ⟨1, by decide⟩
    pool := { items := [{ value := 7 }] } }

example : family.count = 1 := rfl
example : Family.Entry.mk 2 = family.entry := rfl
example : Family.Pool.Item.mk 7 = { value := 7 } := rfl
example : Family.mk family.entry family.selected family.pool = family := rfl

-- 内部クラスは外側の先行メンバーを参照し、参照した値を引数に取り込む。
-- 型の中では self. と Graph.self. を省略できる。
class Graph:
  field Vertex : Type
  def Path : Type := List self.Vertex

  class Edge:
    field source : Vertex
    field target : Graph.self.Vertex
    def route : Path := [self.source, self.target]

  -- 外側の本体では、Edge は self.Edge と読む。
  field edges : List Edge
  def sources : List Vertex := self.edges.map (·.source)

  -- 二段の入れ子では、中間の Pool も Vertex を取り込む。
  class Pool:
    field members : List Vertex
    class Item:
      field vertex : Vertex
      prop inPool : vertex ∈ members
    field items : List Item

  -- 後続の内部クラスでも、Edge を同じ Vertex に適用して読む。
  class Walk:
    field steps : List Edge

  field pool : Pool

  -- 束縛変数と同じ名前は、メンバーとして読まない。
  prop reflexive : ∀ edges : Nat, edges = edges

def graph : Graph :=
  { Vertex := Fin 3
    edges := [{ source := 0, target := 1 }, { source := 1, target := 2 }]
    pool := { members := [0], items := [{ vertex := 0, inPool := by simp }] }
    reflexive := fun _ => rfl }

example : graph.sources = ([0, 1] : List (Fin 3)) := rfl
example : graph.edges.map (·.route) = ([[0, 1], [1, 2]] : List (List (Fin 3))) := rfl

-- 内部クラスの型は g.Edge と書く。その構造体は Graph.Edge.Class である。
example (g : Graph) (a b : g.Vertex) : g.Edge := { source := a, target := b }
example (g : Graph) (e : g.Edge) : g.Path := e.route
example (g : Graph) (p : g.Pool) (item : p.Item) : item.vertex ∈ p.members := item.inPool
example (g : Graph) (walk : g.Walk) : List g.Edge := walk.steps

-- 辺の型は、取り込んだ頂点の型だけで決まる。
example : graph.Edge = Graph.Edge.Class (Fin 3) := rfl

/-- error: 'Broken.self.missing' does not refer to a preceding member of the outer class 'Broken' -/
#guard_msgs in
class Broken:
  field Vertex : Type
  class Edge:
    field source : Broken.self.missing

-- クラスの型引数は、メソッドを呼ぶときに self から推論する。
class Wrapped (α : Type):
  field value : α
  def get : α := self.value

def wrapped : Wrapped Nat := { value := 7 }

example : wrapped.get = 7 := rfl
example : Wrapped.mk 7 = wrapped := rfl

-- static def の型を、内部クラスのフィールドと外側のメソッドから使う。
class StaticTypes:
  static def Values (size : Nat) : Type := Fin (size + 1)

  class Entry (size : Nat):
    field value : Values size

  field entry : Entry 3
  def value : Values 3 := self.entry.value

def staticTypes : StaticTypes := { entry := { value := ⟨2, by decide⟩ } }

example : StaticTypes.Values 3 = Fin 4 := rfl
example : staticTypes.value.val = 2 := rfl
example : StaticTypes.mk { value := ⟨2, by decide⟩ } = staticTypes := rfl

-- implements に型クラスの型を並べ、override したメソッドが同じ名前のフィールドを与える。
class WithInhabited implements Inhabited Index:
  field size : Nat
  def Index : Type := Fin (self.size + 1)
  override def default : Index := ⟨self.size, by omega⟩

def withInhabited : WithInhabited := { size := 2 }

-- 通常の Fin の既定値 0 ではなく、このクラスで指定した値を使う。
example : (default : withInhabited.Index).val = 2 := rfl
example : withInhabited.toInhabited.default.val = 2 := rfl

-- implements は保存項目を追加しない。
example : WithInhabited.mk 2 = withInhabited := rfl

-- 圏を実装する。メンバーの名前は Category のフィールドの名前と同じにする。
class DiscreteCategory implements CategoryTheory.Category.{0} Obj:
  field Obj : Type
  override def Hom (a b : Obj) : Type := PLift (a = b)
  override def id (a : Obj) : Hom a a := ⟨rfl⟩
  override def comp {a b c : Obj} (f : Hom a b) (g : Hom b c) : Hom a c :=
    ⟨f.down.trans g.down⟩
  override lemma id_comp {a b : Obj} (f : Hom a b) : comp (id a) f = f := rfl
  override lemma comp_id {a b : Obj} (f : Hom a b) : comp f (id b) = f := rfl
  override lemma assoc {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d) :
      comp (comp f g) h = comp f (comp g h) := rfl

example (D : DiscreteCategory) : CategoryTheory.Category D.Obj := inferInstance
example (D : DiscreteCategory) (a : D.Obj) : CategoryTheory.CategoryStruct.id a = D.id a := rfl

-- override したフィールドの型は、ほかのフィールドに依存しなければ省略でき、型クラスのフィールドの型になる。
class FaithfulFunctor {C : Type} {D : Type} [CategoryTheory.Category.{0} C]
    [CategoryTheory.Category.{0} D] implements toFunctor.Faithful:
  field toFunctor : CategoryTheory.Functor C D
  override prop map_injective

example {C D : Type} [CategoryTheory.Category.{0} C] [CategoryTheory.Category.{0} D]
    (F : FaithfulFunctor (C := C) (D := D)) : F.toFunctor.Faithful := inferInstance

-- 型クラスでない構造体も実装できる。そのときは値 C.toX を instance にしない。
structure Pair where
  first : Nat
  second : Nat

class Swapped implements Pair:
  field value : Pair
  override def first : Nat := self.value.second
  override def second : Nat := self.value.first

example : (Swapped.mk ⟨1, 2⟩).toPair = ⟨2, 1⟩ := rfl

-- private を付けたメンバーは、そのクラスの本体と内部クラスからだけ参照できる。
class WithPrivate:
  field size : Nat
  private field secret : Nat
  private def double : Nat := self.size * 2
  def quadruple : Nat := self.double * 2

  class Part:
    field index : Fin size
    def shifted : Nat := WithPrivate.self.double + self.index.val

example : ({ size := 3, secret := 0 } : WithPrivate).quadruple = 12 := rfl

-- ほかのクラスでも、private なフィールドに値を与えて値を作れる。
class MakesPrivate:
  field size : Nat
  def made : WithPrivate := { size := self.size, secret := 0 }

-- ほかのクラスから、private なメソッドとフィールドは参照できない。
/--
error: 'ObjectClassTests.WithPrivate.double' is private in class 'ObjectClassTests.WithPrivate' and cannot be used in class 'ObjectClassTests.UsesDouble'
-/
#guard_msgs in
class UsesDouble:
  field value : WithPrivate
  def doubled : Nat := self.value.double

/--
error: 'ObjectClassTests.WithPrivate.secret' is private in class 'ObjectClassTests.WithPrivate' and cannot be used in class 'ObjectClassTests.UsesSecret'
-/
#guard_msgs in
class UsesSecret:
  field value : WithPrivate
  def revealed : Nat := self.value.secret

-- 外側のクラスからも、内部クラスの private は参照できない。
/--
error: 'ObjectClassTests.Wrapper.Item.Class.twice' is private in class 'ObjectClassTests.Wrapper.Item' and cannot be used in class 'ObjectClassTests.Wrapper'
-/
#guard_msgs in
class Wrapper:
  field size : Nat
  class Item:
    field index : Fin size
    private def twice : Nat := self.index.val * 2
  def twiceOf (item : Item) : Nat := item.twice

-- 内部クラスの値を使うと、内部クラスが取り込んだ外側の private なフィールドが、
-- 推論された暗黙の引数として入る。書いた参照ではないので、エラーにしない。
class WithHidden:
  field size : Nat
  private field offset : Nat
  class Slot:
    field index : Fin size
    def shifted : Nat := WithHidden.self.offset + self.index.val

class UsesSlot:
  field owner : WithHidden
  field slot : owner.Slot
  def position : Nat := self.slot.index.val

-- 内部クラスにも private を付けられる。外側のクラスと、その内部クラスからだけ使える。
class Shelf:
  field size : Nat
  private class Slot:
    field index : Fin size
    def value : Nat := self.index.val
  field slots : List Slot
  def total : Nat := (self.slots.map (·.value)).sum
  class Label:
    field slot : Slot
    def value : Nat := self.slot.value

/--
error: class 'ObjectClassTests.Shelf.Slot' is private in class 'ObjectClassTests.Shelf' and cannot be used in class 'ObjectClassTests.UsesShelfSlot'
-/
#guard_msgs in
class UsesShelfSlot:
  field shelf : Shelf
  field slot : shelf.Slot

/--
error: class 'ObjectClassTests.Shelf.Slot' is private in class 'ObjectClassTests.Shelf' and cannot be used in class 'ObjectClassTests.SumsShelf'
-/
#guard_msgs in
class SumsShelf:
  field shelf : Shelf
  def sum : Nat := (self.shelf.slots.map (·.value)).sum

-- 内部クラスの引数の型でも、外側のメソッドを参照できる。
class Paths:
  field Vertex : Type
  def Path : Type := List self.Vertex

  class Joined (p : Path) (q : Path):
    field middle : Vertex
    def route : Path := p ++ self.middle :: q

example : ({ Vertex := Nat } : Paths).Joined [0] [2] := { middle := 1 }

-- 素の Lean のコードからの参照は検査しない。
example (value : WithPrivate) : Nat := value.double

-- 入れ子のクラスでも implements を使える。
class Holder:
  class Box implements Inhabited Nat:
    field value : Nat
    override def default : Nat := self.value + 1
  field box : Box

example : (Holder.Box.toInhabited ⟨6⟩).default = 7 := rfl

-- 型クラスのフィールドをすべて override したあとは、後続のメンバーと内部クラスで、実装を instance として使える。
open CategoryTheory in
class PointedCategory implements Category.{0} Obj:
  field Obj : Type
  override def Hom (a b : Obj) : Type := PLift (a = b)
  override def id (a : Obj) : Hom a a := ⟨rfl⟩
  override def comp {a b c : Obj} (f : Hom a b) (g : Hom b c) : Hom a c :=
    ⟨f.down.trans g.down⟩
  override lemma id_comp {a b : Obj} (f : Hom a b) : comp (id a) f = f := rfl
  override lemma comp_id {a b : Obj} (f : Hom a b) : comp f (id b) = f := rfl
  override lemma assoc {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d) :
      comp (comp f g) h = comp f (comp g h) := rfl
  field point : Obj
  def loop : point ⟶ point := 𝟙 self.point

  class Arrow:
    field source : Obj
    field arrow : source ⟶ point

example (P : PointedCategory) : P.loop = P.id P.point := rfl
example (P : PointedCategory) : P.Arrow := { source := P.point, arrow := P.loop }

-- 対象の型をメソッドで定めた圏を、内部クラスの implements でも使える。
class Tagged implements CategoryTheory.Category.{0} Obj:
  field Tag : Type
  field Data : Tag → Type
  def Obj : Type := Σ t : self.Tag, self.Data t
  override def Hom (a b : Obj) : Type := PLift (a = b)
  override def id (a : Obj) : Hom a a := ⟨rfl⟩
  override def comp {a b c : Obj} (f : Hom a b) (g : Hom b c) : Hom a c :=
    ⟨f.down.trans g.down⟩
  override lemma id_comp {a b : Obj} (f : Hom a b) : comp (id a) f = f := rfl
  override lemma comp_id {a b : Obj} (f : Hom a b) : comp f (id b) = f := rfl
  override lemma assoc {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d) :
      comp (comp f g) h = comp f (comp g h) := rfl

  class Endo implements toFunctor.Faithful:
    field toFunctor : CategoryTheory.Functor Obj Obj
    override prop map_injective

example (T : Tagged) (E : T.Endo) : E.toFunctor.Faithful := inferInstance

-- 内部クラスのメソッドの引数の型でも、外側のメソッドを使える。
class Routes:
  field Vertex : Type
  def Path : Type := List self.Vertex

  class Edge:
    field source : Vertex
    def extend (p : Path) : Path := self.source :: p

example (r : Routes) (e : r.Edge) (p : r.Path) : e.extend p = e.source :: p := rfl

-- 内部クラスは、取り込む引数を参照するインスタンス引数も取り込む。
class Shapes:
  field V : Type

  class Diagram (J : Type) [Inhabited J]:
    field value : J → V

    class Cone:
      field apex : V
      def first : V := Diagram.self.value default

example (s : Shapes) (d : s.Diagram Nat) (c : d.Cone) : c.first = d.value 0 := rfl

/-- error: 'value' is not a field of any class in implements -/
#guard_msgs in
class NoSuchField implements Inhabited Nat:
  override def value : Nat := 0

/-- error: Specify the type of 'size' -/
#guard_msgs in
class MissingType:
  field size

/--
error: The type of 'id' depends on other fields of the implemented class; specify it here
-/
#guard_msgs in
class DependentField implements CategoryTheory.Category.{0} Obj:
  field Obj : Type
  override field Hom : Obj → Obj → Type
  override field id

/-- error: A static def cannot be override -/
#guard_msgs in
class StaticOverride:
  override static def value : Nat := 0

-- フィールドの型は、メソッドの本体を書き写さず、補助の定義の適用を let で束縛して参照する。
-- 補助の定義は、メソッドが使うフィールドだけを取る。
class Chain:
  field a : Nat
  field b : Nat
  def next : Nat := self.b + 1
  def bound : Nat := self.next + self.next
  field below : Fin self.bound

/--
info: ObjectClassTests.Chain.below (self : Chain) :
  let bound := Chain.bound._impl self.b;
  Fin bound
-/
#guard_msgs in
#check Chain.below

/-- info: ObjectClassTests.Chain.bound._impl : ℕ → ℕ -/
#guard_msgs in
#check Chain.bound._impl

-- 本体が先行するメソッドを名前で参照するときは、補助の定義の中で、そのメソッドの本体を書き写す。
class ByName:
  field n : Nat
  def double : Nat := self.n + self.n
  lemma le_double : self.n ≤ self.double := by unfold double; omega
  prop same : self.le_double = self.le_double

example (x : ByName) : x.n ≤ x.double := x.le_double

/-- info: ByName.le_double._impl : ∀ (n : ℕ), n ≤ n + n -/
#guard_msgs in
#check @ByName.le_double._impl

-- 本体にエラーがあっても、エラーから回復した補助の定義を残し、エラーは一度だけ報告する。
-- 後続のメソッドとフィールドの型は、その補助の定義を使う。
/-- error: Unknown identifier `missing` -/
#guard_msgs in
class Broken:
  field n : Nat
  def bad : Nat := missing + self.n
  def next : Nat := self.bad + 1
  field v : Fin self.next

/-- info: Broken.next._impl : ℕ → ℕ -/
#guard_msgs in
#check @Broken.next._impl

-- 補助の定義と本物のメソッドは同じ本体を elaborate するが、警告は一度だけ報告する。
/-- warning: declaration uses `sorry` -/
#guard_msgs in
class WithSorry:
  field n : Nat
  lemma same : self.n = self.n := sorry

-- 型が命題であるメンバーは、field の代わりに prop、def の代わりに lemma で宣言する。lemma は theorem になる。
class WithProps:
  field n : Nat
  prop pos : 0 < self.n
  def next : Nat := self.n + 1
  lemma next_pos : 0 < self.next := by unfold next; omega
  static lemma zero_le (m : Nat) : 0 ≤ m := Nat.zero_le m

example (x : WithProps) : 0 < x.n + 1 := x.next_pos

/-- info: theorem ObjectClassTests.WithProps.next_pos : ∀ (self : WithProps), 0 < self.next -/
#guard_msgs (info, drop error) in
#print sig WithProps.next_pos

-- キーワードと型が合わなければエラーにする。
/-- error: The type of 'p' is a proposition; declare it with 'prop' instead of 'field' -/
#guard_msgs in
class FieldForProposition:
  field p : 1 = 1

/-- error: The type of 'n' is not a proposition; declare it with 'field' instead of 'prop' -/
#guard_msgs in
class PropForData:
  prop n : Nat

/-- error: The type of 'd' is a proposition; declare it with 'lemma' instead of 'def' -/
#guard_msgs in
class DefForProof:
  def d : 1 = 1 := rfl

/--
error: type of theorem `ObjectClassTests.LemmaForData.l` is not a proposition
  ℕ
-/
#guard_msgs in
class LemmaForData:
  lemma l : Nat := 0

/-- error: The type of 's' is a proposition; declare it with 'static lemma' instead of 'static def' -/
#guard_msgs in
class StaticDefForProof:
  static def s : 1 = 1 := rfl

-- 証明の後回し（deferred）。証明の位置に deferred と書くと、その命題が証明責務になる。
-- 証明責務は、命題の証明を一つもつ型クラスであり、宣言はそれを instance の引数に取る。
-- 名前のない穴は、フィールド名か名前付き引数の名前を証明責務の名前にする。本体まるごとなら proof にする。
class DeferredMor (n : Nat) (m : Nat):
  field fc : Fin n → Fin m
  prop mono : ∀ x y, x ≤ y → fc x ≤ fc y

class DeferredOps:
  static def compose {n m k : Nat} (f : DeferredMor n m) (g : DeferredMor m k) : DeferredMor n k :=
    { fc := g.fc ∘ f.fc
      mono := fun x y h => deferred }
  -- 証明責務をもつ宣言を使うと、その証明責務を引き継ぐ。
  static def twice {n : Nat} (f : DeferredMor n n) : DeferredMor n n := DeferredOps.compose f f
  static lemma compose_fc {n m k : Nat} (f : DeferredMor n m) (g : DeferredMor m k) :
      (DeferredOps.compose f g).fc = g.fc ∘ f.fc := deferred
  -- deferred を使わない宣言は、今までどおりに展開する。
  static def plain : Nat := 3

/--
info: @DeferredOps.twice : [DeferredOps.compose.mono.Obligation] → {n : ℕ} → DeferredMor n n → DeferredMor n n
-/
#guard_msgs (whitespace := lax) in
#check @DeferredOps.twice
/--
info: @DeferredOps.compose_fc : ∀ [inst : DeferredOps.compose.mono.Obligation] [DeferredOps.compose_fc.proof.Obligation]
  {n m k : ℕ} (f : DeferredMor n m) (g : DeferredMor m k), (DeferredOps.compose f g).fc = g.fc ∘ f.fc
-/
#guard_msgs (whitespace := lax) in
#check @DeferredOps.compose_fc
/--
info: DeferredOps.plain : ℕ
-/
#guard_msgs (whitespace := lax) in
#check @DeferredOps.plain

-- メソッドとクラスの lemma。データの中の証明にも名前を付けられる。
class DeferredBounded:
  field k : Nat
  def least : {n : Nat // k ≤ n} := ⟨self.k, deferred le⟩
  def next : Nat := self.least.val + 1
  lemma next_pos : 0 < next := deferred

/--
info: @DeferredBounded.next_pos : ∀ [inst : DeferredBounded.least.le.Obligation] [DeferredBounded.next_pos.proof.Obligation]
  (self : DeferredBounded), 0 < self.next
-/
#guard_msgs (whitespace := lax) in
#check @DeferredBounded.next_pos

-- 型クラスの法則を後回しにする。値 C.toX も証明責務を引き継ぐ。
class DeferredDiscrete implements CategoryTheory.Category.{0} Obj:
  field Obj : Type
  override def Hom (a b : Obj) : Type := PLift (a = b)
  override def id (a : Obj) : Hom a a := ⟨rfl⟩
  override def comp {a b c : Obj} (f : Hom a b) (g : Hom b c) : Hom a c :=
    ⟨f.down.trans g.down⟩
  override lemma id_comp {a b : Obj} (f : Hom a b) : comp (id a) f = f := deferred
  override lemma comp_id {a b : Obj} (f : Hom a b) : comp f (id b) = f := deferred
  override lemma assoc {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d) :
      comp (comp f g) h = comp f (comp g h) := deferred

/--
info: @DeferredDiscrete.toCategory : [DeferredDiscrete.id_comp.proof.Obligation] →
  [DeferredDiscrete.comp_id.proof.Obligation] →
    [DeferredDiscrete.assoc.proof.Obligation] → (self : DeferredDiscrete) → CategoryTheory.Category.{0, 0} self.Obj
-/
#guard_msgs (whitespace := lax) in
#check @DeferredDiscrete.toCategory

-- トップレベルの theorem と def。
theorem deferredTop (n : Nat) : n + 0 = n := deferred
def deferredTopDef (n : Nat) : {m : Nat // m = n} := ⟨n, deferred same⟩

-- 証明は provide で与え、provided で証明責務を埋めた値を得る（ふつうは別のファイルに書く）。
provide DeferredOps.compose.mono := fun f g _ _ h => g.mono _ _ (f.mono _ _ h)
provide DeferredOps.compose_fc.proof := fun _ _ => rfl
example (f : DeferredMor 1 1) : ((provided DeferredOps.twice) f).fc = f.fc ∘ f.fc :=
  (provided DeferredOps.compose_fc) f f

provide DeferredBounded.least.le := fun _ => Nat.le_refl _
provide DeferredBounded.next_pos.proof := fun _ => Nat.succ_pos _
example (B : DeferredBounded) : 0 < (provided DeferredBounded.next) B :=
  (provided DeferredBounded.next_pos) B

provide DeferredDiscrete.id_comp.proof := by intros; rfl
provide DeferredDiscrete.comp_id.proof := by intros; rfl
provide DeferredDiscrete.assoc.proof := by intros; rfl
example (D : DeferredDiscrete) (a : D.Obj) :
    letI := (provided DeferredDiscrete.toCategory) D
    CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.id a)
      (CategoryTheory.CategoryStruct.id a) = CategoryTheory.CategoryStruct.id a := by
  simp

-- 証明責務をもつ toX は、証明のファイルで provided を通して instance にする。
instance (D : DeferredDiscrete) : CategoryTheory.Category.{0} D.Obj :=
  (provided DeferredDiscrete.toCategory) D
example (D : DeferredDiscrete) (a : D.Obj) :
    CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.id a)
      (CategoryTheory.CategoryStruct.id a) = CategoryTheory.CategoryStruct.id a := by
  simp

-- 証明責務をもつ宣言（DeferredOps.twice）と最後の名前が同じだけの宣言は、ふつうに展開する。
-- 後回しの経路に入ると、再帰の定義が通らない。
class DeferredUnrelated:
  static def twice (n : Nat) : Nat :=
    match n with
    | 0 => 0
    | k + 1 => DeferredUnrelated.twice k + 2

example : DeferredUnrelated.twice 3 = 6 := by decide

provide deferredTop.proof := fun _ => rfl
provide deferredTopDef.same := fun _ => rfl
example : ((provided deferredTopDef) 3).val = 3 := rfl

/--
info: 'ObjectClassTests.deferredTop' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms deferredTop

-- 型クラスを実装した後のメンバーの本体には letI が付くが、本体がまるごと deferred なら証明責務の名前は proof になる。
class DeferredAfterImplements implements CategoryTheory.Category.{0} Obj:
  field Obj : Type
  override def Hom (a b : Obj) : Type := PLift (a = b)
  override def id (a : Obj) : Hom a a := ⟨rfl⟩
  override def comp {a b c : Obj} (f : Hom a b) (g : Hom b c) : Hom a c :=
    ⟨f.down.trans g.down⟩
  override lemma id_comp {a b : Obj} (f : Hom a b) : comp (id a) f = f := deferred
  override lemma comp_id {a b : Obj} (f : Hom a b) : comp f (id b) = f := deferred
  override lemma assoc {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d) :
      comp (comp f g) h = comp f (comp g h) := deferred
  lemma id_id (a : Obj) : comp (id a) (id a) = id a := deferred

provide DeferredAfterImplements.id_comp.proof := by intros; rfl
provide DeferredAfterImplements.comp_id.proof := by intros; rfl
provide DeferredAfterImplements.assoc.proof := by intros; rfl
provide DeferredAfterImplements.id_id.proof := by intros; rfl

-- private な補助のメソッドが公開メソッドの証明責務にだけ現れても、ほかのクラスから公開メソッドを使える。
class DeferredPrivateHelper:
  field n : Nat
  private def helper : Nat := self.n
  def pub : Nat := (⟨self.n, deferred⟩ : {m : Nat // m = self.helper}).val

class DeferredPrivateUser:
  field p : DeferredPrivateHelper
  def use : Nat := self.p.pub + 1

-- 宇宙多相の宣言に証明責務が二つ以上あっても、provided で埋められる。
universe u

structure DeferredTwo (α : Type u) where
  x : α
  p : x = x
  q : True ∧ x = x

class DeferredPoly (α : Type u):
  field x : α
  def two : DeferredTwo α := { x := self.x, p := deferred, q := deferred }

provide DeferredPoly.two.p := fun _ => rfl
provide DeferredPoly.two.q := fun _ => ⟨trivial, rfl⟩
example : ((provided DeferredPoly.two) ⟨(3 : Nat)⟩).x = 3 := rfl

-- 構造体の値の末尾の `..` で省略した命題のフィールドは、フィールドの名前の証明責務になる。
class DeferredEllipsis (α : Type u):
  field x : α
  def two : DeferredTwo α := { x := self.x, .. }
  static def make (a : α) : DeferredTwo α := { x := a, .. }

provide DeferredEllipsis.two.p := fun _ => rfl
provide DeferredEllipsis.two.q := fun _ => ⟨trivial, rfl⟩
provide DeferredEllipsis.make.p := fun _ => rfl
provide DeferredEllipsis.make.q := fun _ => ⟨trivial, rfl⟩
example : ((provided DeferredEllipsis.two) ⟨(3 : Nat)⟩).x = 3 := rfl
example : ((provided DeferredEllipsis.make) (3 : Nat)).x = 3 := rfl

-- 既定値（自動証明）をもつ命題のフィールドも、`..` で省けば既定値を使わずに証明責務になる。
structure DeferredWithDefault where
  x : Nat
  p : x = x := by rfl
  q : x + 0 = x := by fail "never used"

class DeferredEllipsisDefault:
  field n : Nat
  def v : DeferredWithDefault := { x := self.n, .. }

provide DeferredEllipsisDefault.v.p := fun _ => rfl
provide DeferredEllipsisDefault.v.q := fun _ => rfl

-- `match` のパターンの `..` は、証明の後回しの経路に入れない（再帰も書ける）。
class DeferredMatchPattern:
  static def sum (l : List DeferredWithDefault) : Nat :=
    match l with
    | [] => 0
    | { x, .. } :: rest => x + DeferredMatchPattern.sum rest

structure DeferredPoint where
  a : Nat
  b : Nat
  h : a = a

/--
error: `..` で省略したフィールド b が決まらない（省略できるのは命題のフィールドだけ）
-/
#guard_msgs in
class DeferredEllipsisData:
  field n : Nat
  def point : DeferredPoint := { a := self.n, .. }

-- 宇宙変数を宣言せずに Type v と書いても、証明の後回しの経路で自動で束縛する。
theorem deferredAutoUniverse (α : Type v) (a : α) : a = a := deferred

provide deferredAutoUniverse.proof := fun _ _ => rfl

-- 型クラスの法則を override しないと、値 toX の証明責務になる。後のメンバーにも引き継がれる。
class DeferredOmitLaws implements CategoryTheory.Category.{0} Obj:
  field Obj : Type
  override def Hom (a b : Obj) : Type := PLift (a = b)
  override def id (a : Obj) : Hom a a := ⟨rfl⟩
  override def comp {a b c : Obj} (f : Hom a b) (g : Hom b c) : Hom a c :=
    ⟨f.down.trans g.down⟩
  def idHom (a : Obj) : Hom a a := CategoryTheory.CategoryStruct.id a

provide DeferredOmitLaws.toCategory.id_comp := by intros; rfl
provide DeferredOmitLaws.toCategory.comp_id := by intros; rfl
provide DeferredOmitLaws.toCategory.assoc := by intros; rfl

instance (x : DeferredOmitLaws) : CategoryTheory.Category x.Obj :=
  (provided DeferredOmitLaws.toCategory) x
example (x : DeferredOmitLaws) (a : x.Obj) : (provided DeferredOmitLaws.idHom) x a = x.id a := rfl

-- implements に、前の型クラスを instance として使う型クラスを並べられる。
class DeferredMag (α : Type) where
  op : α → α → α

class DeferredHasUnit (α : Type) [DeferredMag α] where
  e : α
  e_op : ∀ a : α, DeferredMag.op e a = a

class DependentImplements implements DeferredMag Carrier, DeferredHasUnit Carrier:
  field Carrier : Type
  field mul : Carrier → Carrier → Carrier
  field one : Carrier
  prop one_mul : ∀ a, mul one a = a
  override def op (a b : Carrier) : Carrier := self.mul a b
  override def e : Carrier := self.one
  override lemma e_op (a : Carrier) : DeferredMag.op e a = a := self.one_mul a

-- 命題だけの型クラスを override せずに並べると、本体の後で、前の型の instance の下で作る。
class DeferredComm (α : Type) [DeferredMag α] : Prop where
  comm : ∀ a b : α, DeferredMag.op a b = DeferredMag.op b a

class DependentLawOnly implements DeferredMag Carrier, DeferredComm Carrier:
  field Carrier : Type
  field mul : Carrier → Carrier → Carrier
  override def op (a b : Carrier) : Carrier := self.mul a b

example (c : DependentImplements) (a : c.Carrier) :
    DeferredMag.op (DeferredHasUnit.e : c.Carrier) a = a := DeferredHasUnit.e_op a

-- 証明責務の名前が見つからないときと、証明責務をまだ与えていないとき。
/--
error: 証明責務 DeferredUnprovided.x は見つからない
-/
#guard_msgs (whitespace := lax) in
provide DeferredUnprovided.x := rfl

theorem deferredLater : 2 = 2 := deferred
/--
error: 証明責務 ObjectClassTests.deferredLater.proof がまだ与えられていない（provide ObjectClassTests.deferredLater.proof := … と書く）
-/
#guard_msgs (whitespace := lax) in
example : 2 = 2 := provided deferredLater

-- deferred は証明の位置にだけ書ける。
/--
error: deferred は証明の位置にだけ書ける。期待される型：ℕ
-/
#guard_msgs (whitespace := lax) in
class DeferredData:
  static def d : Nat := deferred

-- deferred はフィールドの型や、ふつうの example では使えない。
/--
error: deferred は、クラスのメンバー（def, lemma, static def, static lemma）か、トップレベルの theorem と def の中でだけ書ける。フィールドの型では使えない
-/
#guard_msgs (whitespace := lax) in
example : 1 = 1 := deferred

-- 証明を後回しにしたメソッドは、フィールドの型からは使えない。
/--
error: フィールド below の型は、メンバー bound を使えない。bound は、証明を後回しにしたか、クラスの値そのもの（self）を使うか、そのようなメンバーを使うので、構造体の後で決まる。フィールドの型で使う値は、構造体より前に決まらなければならない
-/
#guard_msgs (whitespace := lax) in
class DeferredInFieldType:
  field k : Nat
  lemma pos : 0 < k + 1 := deferred
  def bound : {n : Nat // 0 < n} := ⟨self.k + 1, deferred⟩
  field below : Fin self.bound.val

-- 証明責務をもつ値 toX も instance になる。証明を与える前でも、後続の宣言はその instance を使える。
-- 使った宣言は、証明責務を instance の引数として引き継ぐ。
class DeferredLawful (α : Type) where
  op : α → α → α
  op_idem : ∀ a b, op a b = op a b

-- 法則を省いた外側の実装を使う内部クラスは、外側の値を引数に取り、外側の構造体の後で宣言する。
-- 型は、取り込む内部クラスと同じく self.Square と書ける。
class DeferredBase implements DeferredLawful Carrier:
  field Carrier : Type
  field f : Carrier → Carrier → Carrier
  override def op : Carrier → Carrier → Carrier := self.f
  class Square:
    field a : Carrier
    field sq : Carrier
    prop is_sq : sq = DeferredLawful.op a a
    lemma idem (b : DeferredBase.self.Carrier) : DeferredLawful.op a b = DeferredLawful.op a b :=
      DeferredLawful.op_idem _ _
  class Pair:
    field left : Square
    field right : Square
  def diagonal (s : Square) : Carrier := s.sq

/--
info: @DeferredBase.toDeferredLawful : [DeferredBase.toDeferredLawful.op_idem.Obligation] →
  (self : DeferredBase) → DeferredLawful self.Carrier
-/
#guard_msgs (whitespace := lax) in
#check @DeferredBase.toDeferredLawful
/--
info: @DeferredBase.Square : [DeferredBase.toDeferredLawful.op_idem.Obligation] → DeferredBase → Type
-/
#guard_msgs (whitespace := lax) in
#check @DeferredBase.Square
/--
info: @DeferredBase.Square.Class.is_sq : ∀ [inst : DeferredBase.toDeferredLawful.op_idem.Obligation]
  {«DeferredBase.self» : DeferredBase} (self : DeferredBase.Square.Class «DeferredBase.self»),
  self.sq = DeferredLawful.op self.a self.a
-/
#guard_msgs (whitespace := lax) in
#check @DeferredBase.Square.Class.is_sq
/--
info: @DeferredBase.Pair.Class.left : [inst : DeferredBase.toDeferredLawful.op_idem.Obligation] →
  {«DeferredBase.self» : DeferredBase} →
    DeferredBase.Pair.Class «DeferredBase.self» → DeferredBase.Square.Class «DeferredBase.self»
-/
#guard_msgs (whitespace := lax) in
#check @DeferredBase.Pair.Class.left
/--
info: @DeferredBase.diagonal : [inst : DeferredBase.toDeferredLawful.op_idem.Obligation] →
  (self : DeferredBase) → self.Square → self.Carrier
-/
#guard_msgs (whitespace := lax) in
#check @DeferredBase.diagonal

-- 下流の def、theorem、structure、クラスとその内部クラスも、instance を使えば証明責務を引き継ぐ。
-- 使わない宣言は変わらない。
def deferredTwice (x : DeferredBase) (a : x.Carrier) : x.Carrier := DeferredLawful.op a a
theorem deferredTwice_idem (x : DeferredBase) (a b : x.Carrier) :
    DeferredLawful.op a b = DeferredLawful.op a b := DeferredLawful.op_idem a b
structure DeferredPair (x : DeferredBase) where
  a : x.Carrier
  h : DeferredLawful.op a a = a
class DeferredUser:
  field x : DeferredBase
  field a : x.Carrier
  prop idem : DeferredLawful.op a a = a
  class Inner:
    field b : DeferredUser.self.x.Carrier
    prop eq : DeferredLawful.op b DeferredUser.self.a = b
def deferredUnrelated (n : Nat) : Nat := n + 1

/--
info: @deferredTwice : [DeferredBase.toDeferredLawful.op_idem.Obligation] → (x : DeferredBase) → x.Carrier → x.Carrier
-/
#guard_msgs (whitespace := lax) in
#check @deferredTwice
/--
info: @deferredTwice_idem : ∀ [inst : DeferredBase.toDeferredLawful.op_idem.Obligation] (x : DeferredBase)
  (a b : x.Carrier), DeferredLawful.op a b = DeferredLawful.op a b
-/
#guard_msgs (whitespace := lax) in
#check @deferredTwice_idem
/--
info: @DeferredPair : [DeferredBase.toDeferredLawful.op_idem.Obligation] → DeferredBase → Type
-/
#guard_msgs (whitespace := lax) in
#check @DeferredPair
/--
info: @DeferredUser : [DeferredBase.toDeferredLawful.op_idem.Obligation] → Type 1
-/
#guard_msgs (whitespace := lax) in
#check @DeferredUser
/--
info: @DeferredUser.Inner : [inst : DeferredBase.toDeferredLawful.op_idem.Obligation] → DeferredUser → Type
-/
#guard_msgs (whitespace := lax) in
#check @DeferredUser.Inner
/--
info: deferredUnrelated : ℕ → ℕ
-/
#guard_msgs (whitespace := lax) in
#check @deferredUnrelated

-- 法則を省いた実装の後には、フィールドを置けない（実装の値は、構造体の後で決まる）。
/--
error: フィールド extra は、法則を省いた実装 toDeferredLawful の後には置けない（toDeferredLawful は証明が要るので、値が構造体の後で決まり、フィールドの型では使えない）。フィールド（field, prop）は toDeferredLawful が決まる前に置く。フィールドの型で toDeferredLawful を使うには、実装するクラスを分け、その値をフィールドにもつクラスに書く
-/
#guard_msgs (whitespace := lax) in
class DeferredFieldAfter implements DeferredLawful Carrier:
  field Carrier : Type
  field f : Carrier → Carrier → Carrier
  override def op : Carrier → Carrier → Carrier := self.f
  field extra : Carrier

-- 外側の値そのもの（C.self）を使う内部クラスも、外側の値を引数に取る。
class DeferredWhole:
  field X : Type
  class Point:
    field p : DeferredWhole.self.X
    def owner : DeferredWhole := DeferredWhole.self
  def first (q : Point) : X := q.p

/--
info: @DeferredWhole.Point.Class.owner : {«DeferredWhole.self» : DeferredWhole} →
  DeferredWhole.Point.Class «DeferredWhole.self» → DeferredWhole
-/
#guard_msgs (whitespace := lax) in
#check @DeferredWhole.Point.Class.owner
example (w : DeferredWhole) (q : w.Point) : q.owner = w := rfl

-- 外側の値を引数に取る内部クラスは、外側のフィールドの型では使えない。
/--
error: 内部クラス Point は、フィールドの型では使えない（Point は、構造体の後で決まる外側のメンバーか、外側の値そのものを使うので、外側の構造体の後で宣言する）
-/
#guard_msgs (whitespace := lax) in
class DeferredWholeField:
  field X : Type
  class Point:
    field p : DeferredWholeField.self.X
    def owner : DeferredWholeField := DeferredWholeField.self
  field q : Point

-- 証明責務をもつ instance は、証明を与える前でも解決の候補になる。
-- 証明責務を使える状態で先に読むので、別の instance（deferredPickFirst）に落ちない。
class DeferredPick (α : Type) where
  pick : α → α → α
instance deferredPickFirst : DeferredPick Nat := ⟨fun a _ => a⟩
theorem deferredPickLaw : ∀ a b : Nat, a * b = b * a := deferred
@[reducible] def deferredPickSecond : DeferredPick Nat := have := deferredPickLaw; ⟨fun _ b => b⟩
attribute [instance] deferredPickSecond
def deferredPicked : Nat := DeferredPick.pick 1 2

/--
info: @deferredPicked : [deferredPickLaw.proof.Obligation] → ℕ
-/
#guard_msgs (whitespace := lax) in
#check @deferredPicked

-- 属性や修飾子の付いた theorem も、証明責務を引き継ぐ（別の instance に落ちない）。使わなければ引き継がない。
@[simp] theorem deferredPicked_eq : DeferredPick.pick 1 2 = 2 := rfl
private theorem deferredPickedHidden : DeferredPick.pick 1 2 = 2 := deferredPicked_eq
@[simp] theorem deferredPlain (n : ℕ) : n + 0 = n := rfl

/--
info: @deferredPicked_eq : ∀ [inst : deferredPickLaw.proof.Obligation], DeferredPick.pick 1 2 = 2
-/
#guard_msgs (whitespace := lax) in
#check @deferredPicked_eq

/--
info: deferredPlain : ∀ (n : ℕ), n + 0 = n
-/
#guard_msgs (whitespace := lax) in
#check @deferredPlain

-- 属性の付いた theorem の誤りは、証明責務を使える状態でのエラーで報告する（instance の不足のエラーで隠さない）。
/--
error: Type mismatch
  "no"
has type
  String
of sort `Type` but is expected to have type
  DeferredPick.pick 1 2 = 2
of sort `Prop`
-/
#guard_msgs in
@[simp] theorem deferredPickedWrong : DeferredPick.pick 1 2 = 2 := "no"

-- mutual の中の宣言も、証明責務を引き継ぐ（別の instance に落ちない）。
mutual
  def deferredPickEven : ℕ → ℕ
    | 0 => DeferredPick.pick 1 2
    | n + 1 => deferredPickOdd n
  def deferredPickOdd : ℕ → ℕ
    | 0 => 0
    | n + 1 => deferredPickEven n
end

/--
info: @deferredPickEven : [deferredPickLaw.proof.Obligation] → ℕ → ℕ
-/
#guard_msgs (whitespace := lax) in
#check @deferredPickEven

-- 宇宙多相の証明責務は、一つの宣言の中で、二通りの宇宙で使える。本体だけが使う theorem も引き継ぐ。
theorem deferredPolyLaw (α : Type u) (a : α) : a = a := deferred
theorem deferredPolyUse (n : Nat) (t : Type) : n = n ∧ t = t :=
  ⟨deferredPolyLaw Nat n, deferredPolyLaw Type t⟩

/--
info: @deferredPolyUse : ∀ [deferredPolyLaw.proof.Obligation.{1}] [deferredPolyLaw.proof.Obligation.{0}] (n : ℕ) (t : Type),
  Eq.{1} n n ∧ Eq.{2} t t
-/
#guard_msgs (whitespace := lax) in
set_option pp.universes true in
#check @deferredPolyUse

-- 証明を与えると、証明責務は instance の解決で埋まる。provided を書かなくてよい。
-- 証明を与えた後の宣言は、証明責務を引数に取らない。
provide DeferredBase.toDeferredLawful.op_idem := fun _ _ _ => rfl
provide deferredPickLaw.proof := Nat.mul_comm
provide deferredPolyLaw.proof := fun _ _ => rfl

example (x : DeferredBase) (a : x.Carrier) : x.Carrier := deferredTwice x a
example (x : DeferredBase) (s : x.Square) : x.Carrier := x.diagonal s
example : deferredPicked = 2 := rfl
example : DeferredPick.pick 1 2 = 2 := deferredPicked_eq
example : deferredPickEven 0 = 2 := by unfold deferredPickEven; rfl
example (n : Nat) (t : Type) : n = n ∧ t = t := deferredPolyUse n t
def deferredAfterProvide (x : DeferredBase) (a : x.Carrier) : x.Carrier := DeferredLawful.op a a

/--
info: deferredAfterProvide : (x : DeferredBase) → x.Carrier → x.Carrier
-/
#guard_msgs (whitespace := lax) in
#check @deferredAfterProvide
/--
info: 'ObjectClassTests.deferredTwice_idem' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms deferredTwice_idem
-- 証明責務の命題は、与えた証明の型と、型クラスのフィールド out の型で読める。
/--
info: @DeferredBase.toDeferredLawful.op_idem.Obligation.out : ∀ [self : DeferredBase.toDeferredLawful.op_idem.Obligation]
  (self : DeferredBase) (a b : self.Carrier), self.op a b = self.op a b
-/
#guard_msgs (whitespace := lax) in
#check @DeferredBase.toDeferredLawful.op_idem.Obligation.out

-- deferred の名前は、deferred と同じ行に続けて書く。最初のメンバーでなくても、括弧の外でも読める。
class DeferredNamed:
  static lemma first (n : Nat) : n + 0 = n := deferred
  static lemma second (n : Nat) : n + 0 = n := deferred named
  static lemma third (n m : Nat) : n + 0 = n ∧ m + 0 = m :=
    by
      constructor
      · exact deferred left
      · exact deferred right

/--
info: @DeferredNamed.second : ∀ [DeferredNamed.second.named.Obligation] (n : ℕ), n + 0 = n
-/
#guard_msgs (whitespace := lax) in
#check @DeferredNamed.second

/--
info: @DeferredNamed.third : ∀ [DeferredNamed.third.left.Obligation] [DeferredNamed.third.right.Obligation] (n m : ℕ),
  n + 0 = n ∧ m + 0 = m
-/
#guard_msgs (whitespace := lax) in
#check @DeferredNamed.third

-- deferred を含むトップレベルの宣言は、修飾子や属性に対応していない。理由を一度だけ報告する。
/--
error: deferred を含むトップレベルの theorem と def は、theorem 名前 引数 : 型 := 本体 の形で書く（修飾子、属性、宣言名に付ける宇宙変数 f.{u}、型の省略、パターンマッチによる定義には対応していない）。属性は、後から attribute [simp] 名前 のように付ける
-/
#guard_msgs in
@[simp] theorem deferredAttributed (n : ℕ) : n + 0 = n := deferred

-- 構造体の値で親の構造体をまとめて与えると（toX := …）、`..` は、その親が含むフィールドを証明責務にしない。
-- 親は一段でなくてもよい。
structure EllipsisBase (α : Type) where
  x : α
  p : x = x
structure EllipsisMid (α : Type) extends EllipsisBase α where
  q : x = x ∧ True
structure EllipsisTop (α : Type) extends EllipsisMid α where
  r : True ∧ x = x

class EllipsisParent:
  field a : ℕ
  def mid : EllipsisMid ℕ := { x := self.a, .. }
  def viaParent : EllipsisTop ℕ := { toEllipsisMid := self.mid, .. }
  def viaGrandparent : EllipsisTop ℕ := { toEllipsisBase := ⟨self.a, rfl⟩, .. }

/--
info: @EllipsisParent.viaParent : [EllipsisParent.mid.p.Obligation] →
  [EllipsisParent.mid.q.Obligation] → [EllipsisParent.viaParent.r.Obligation] → EllipsisParent → EllipsisTop ℕ
-/
#guard_msgs (whitespace := lax) in
#check @EllipsisParent.viaParent

/--
info: @EllipsisParent.viaGrandparent : [EllipsisParent.viaGrandparent.q.Obligation] →
  [EllipsisParent.viaGrandparent.r.Obligation] → EllipsisParent → EllipsisTop ℕ
-/
#guard_msgs (whitespace := lax) in
#check @EllipsisParent.viaGrandparent

-- 実装した値 toX は、ふつうのメンバーである。型の中では名前だけで書ける。型クラスでない構造体でも同じ。
structure MemberFun (A B : Type) where
  app : A → B
  law : ∀ a : A, app a = app a
structure MemberFun.Extra {A B : Type} (F : MemberFun A B) where
  pt : A
  ok : F.app pt = F.app pt
class MemberFun.Good {A B : Type} (F : MemberFun A B) where
  pt : A
  ok : F.app pt = F.app pt
class MemberFun.Strict {A B : Type} (F : MemberFun A B) : Prop where
  strict : ∀ a, F.app a = F.app a

class ImplementationMember (A : Type) implements MemberFun A A:
  override def app (a : A) : A := a
  def viaBody : MemberFun A A := self.toMemberFun
  def viaType (x : A) : { y : A // y = toMemberFun.app x } := ⟨x, rfl⟩
  class Inner implements toMemberFun.Extra:
    field a0 : A
    override def pt : A := self.a0

example (A : Type) (x : A) : (ImplementationMember.viaType x).val = x := rfl
/--
info: @ImplementationMember.Inner.Class.toExtra : [inst : ImplementationMember.toMemberFun.law.Obligation] →
  [ImplementationMember.Inner.Class.toExtra.ok.Obligation] →
    {A : Type} → ImplementationMember.Inner.Class → ImplementationMember.toMemberFun.Extra
-/
#guard_msgs (whitespace := lax) in
#check @ImplementationMember.Inner.Class.toExtra

-- implements の型は、名前で書かなくてもよい。引数の値から始まる型（F.Good）も、先行メンバーの下で読む。
-- その実装は、法則を省いても、後続のメンバーの instance になる。
class ValueHeaded {A : Type} (F : MemberFun A A) implements F.Good:
  field a0 : A
  override def pt : A := self.a0
  lemma usesInstance : MemberFun.Good.pt F = a0 := rfl

/--
info: @ValueHeaded.usesInstance : ∀ [inst : ValueHeaded.toGood.ok.Obligation] {A : Type} {F : MemberFun A A}
  (self : ValueHeaded F), MemberFun.Good.pt F = self.a0
-/
#guard_msgs (whitespace := lax) in
#check @ValueHeaded.usesInstance

-- 後の型は、前の型の実装を、値としても使える。
class ValueOfEarlier (A : Type) implements MemberFun A A, toMemberFun.Extra, MemberFun.Strict toMemberFun:
  field a0 : A
  override def app (a : A) : A := a
  override def pt : A := self.a0
  def afterExtra : A := self.toExtra.pt

/--
info: @ValueOfEarlier.toExtra : [inst : ValueOfEarlier.toMemberFun.law.Obligation] →
  [ValueOfEarlier.toExtra.ok.Obligation] → {A : Type} → (self : ValueOfEarlier A) → self.toMemberFun.Extra
-/
#guard_msgs (whitespace := lax) in
#check @ValueOfEarlier.toExtra

/--
info: @ValueOfEarlier.toStrict : ∀ [inst : ValueOfEarlier.toMemberFun.law.Obligation]
  [ValueOfEarlier.toStrict.strict.Obligation] {A : Type} (self : ValueOfEarlier A), self.toMemberFun.Strict
-/
#guard_msgs (whitespace := lax) in
#check @ValueOfEarlier.toStrict
example (c : ValueOfEarlier Nat) : c.afterExtra = c.a0 := rfl

-- 名前が二通りに読める型（open CategoryTheory の下の Functor）は、型を読んで決める。
structure _root_.CategoryTheory.Functor.Pointing {C : Type} [CategoryTheory.Category.{0} C] (F : CategoryTheory.Functor C C) where
  pt : C
  fixed : F.obj pt = F.obj pt

open CategoryTheory in
class AmbiguousHead (C : Type) [Category.{0} C] implements Functor C C:
  field base : C
  override def obj (X : C) : C := X
  override def map {X Y : C} (f : X ⟶ Y) : obj X ⟶ obj Y := f
  def again : C ⥤ C := self.toFunctor
  class Point implements toFunctor.Pointing:
    override def pt : C := AmbiguousHead.self.base

/--
info: @AmbiguousHead.again : [AmbiguousHead.toFunctor.map_id.Obligation] →
  [AmbiguousHead.toFunctor.map_comp.Obligation] →
    {C : Type} → [inst : CategoryTheory.Category.{0, 0} C] → AmbiguousHead C → CategoryTheory.Functor C C
-/
#guard_msgs (whitespace := lax) in
#check @AmbiguousHead.again

example := @AmbiguousHead.Point.toPointing

-- 実装を使うメンバーは、実装ができた後に読む（書いた順によらない）。
class TooEarly (A : Type) implements MemberFun A A:
  def early : MemberFun A A := self.toMemberFun
  override def app (a : A) : A := a

example (A : Type) : TooEarly.early (A := A) = TooEarly.toMemberFun := rfl

-- 実装は、その型のフィールドを与え終えたら、implements に先に並べた型を待たずに作る。フィールドを一つも
-- override しない型の実装は本体の後で作る。後の型は、このときも前の型の実装を instance として使える。
class OrderLaw (X : Type) : Prop where
  holds : ∀ x : X, x = x
class OrderNeeds (X : Type) [OrderLaw X] where
  pt : X
  ok : pt = pt

class OrderedLate (X : Type) implements OrderLaw X, OrderNeeds X:
  field x0 : X
  override def pt : X := self.x0

example (X : Type) (c : OrderedLate X) : c.toOrderNeeds.pt = c.x0 := rfl

class OrderedEarly (A : Type) implements OrderLaw A, MemberFun A A:
  override def app (a : A) : A := a
  def late : MemberFun A A := self.toMemberFun

example (A : Type) : OrderedEarly.late (A := A) = OrderedEarly.toMemberFun := rfl

-- 一つも override しない型を最後に並べれば、前の型の実装は本体の途中でできる。
class OrderedLast (A : Type) implements MemberFun A A, OrderLaw A:
  override def app (a : A) : A := a
  def viaBody : MemberFun A A := self.toMemberFun

-- クラスの値そのもの（self）を使うメソッドは、構造体の後で決まる。内部クラスは、外側の値を通して読む
-- （内側の self とは混ざらない）。
class WholeValue:
  field k : Nat
  def whole : Nat := (id self).k + 1
  def usesWhole : Nat := self.whole + 1
  class Inner:
    field k : Nat
    def outerWhole : Nat := WholeValue.self.whole

example (c : WholeValue) (i : c.Inner) : i.outerWhole = c.k + 1 := rfl
example (c : WholeValue) : c.usesWhole = c.k + 2 := rfl

-- そのメソッドは、フィールドの型では使えない。
/--
error: フィールド positive の型は、メンバー whole を使えない。whole は、証明を後回しにしたか、クラスの値そのもの（self）を使うか、そのようなメンバーを使うので、構造体の後で決まる。フィールドの型で使う値は、構造体より前に決まらなければならない
-/
#guard_msgs in
class WholeValueField:
  field k : Nat
  def whole : Nat := (id self).k
  prop positive : whole > 0

-- static def と static lemma は、クラス自身を使える。構造体の後の、並びの位置で宣言する。
class StaticSelf (n : Nat):
  field k : Nat
  def double : Nat := self.k + self.k
  static def make (n : Nat) (k : Nat) : StaticSelf n := { k := k }
  static lemma make_k (n : Nat) (k : Nat) : (StaticSelf.make n k).k = k := rfl
  static lemma double_eq (n : Nat) (p : StaticSelf n) : p.double = 2 * p.k := deferred
  def viaStatic : Nat := (StaticSelf.make n self.k).k
  class Inner:
    def inner : Nat := (StaticSelf.make n StaticSelf.self.k).k

example (c : StaticSelf 0) : c.viaStatic = c.k := rfl
example (c : StaticSelf 0) : StaticSelf.Inner.inner («StaticSelf.self» := c) = c.k := rfl
/--
info: @StaticSelf.double_eq : ∀ [StaticSelf.double_eq.proof.Obligation] (n : ℕ) (p : StaticSelf n), p.double = 2 * p.k
-/
#guard_msgs (whitespace := lax) in
#check @StaticSelf.double_eq

-- クラス自身を使う static def は、フィールドの型では使えない。
/--
error: フィールド same の型は、クラス自身を使う static def を使えない（その static def は、構造体の後で宣言する）
-/
#guard_msgs in

class StaticSelfField (n : Nat):
  field k : Nat
  static def make (n : Nat) (k : Nat) : StaticSelfField n := { k := k }
  prop same : (StaticSelfField.make n k).k = k

-- 外側の実装は、内部クラスの引数の型でも instance として使える。
class OuterInstanceMag (X : Type) where
  mul : X → X → X
class OuterInstance implements OuterInstanceMag Nat:
  override def mul (a b : Nat) : Nat := a + b
  class Inner (h : OuterInstanceMag.mul (1 : Nat) 2 = 3):
    field q : Nat

example : OuterInstance.Inner rfl := { q := 0 }

-- 型が `∀ {a}, …` のフィールドを、後のメンバーの型と内部クラスが使う。
set_option linter.unusedVariables false in
class ImplicitField:
  field T : Type
  field op : {a : T} → T → T
  prop law : ∀ {a : T} (b : T), op (a := a) b = b
  def twice {a : T} (b : T) : T := self.op (a := a) (self.op (a := a) b)
  prop later : ∀ {a : T} (b : T), twice (a := a) b = b
  class Inner:
    field pt : T
    def moved : T := ImplicitField.self.op (a := self.pt) self.pt
    lemma moved_eq : moved = self.pt := ImplicitField.self.law _

-- 内部クラスの値から、外側の証明のフィールド（law, later）まで推論できる。
example (c : ImplicitField) (i : c.Inner) : i.moved = i.pt := i.moved_eq
example (c : ImplicitField) (i : c.Inner) : c.T := i.moved

/-! ## trait：型クラスになるクラス -/

-- trait は class と同じ書き方で、Lean の型クラスを定義する。メソッドは self を instance の引数に取る。
trait TraitMagma (X : Type):
  field mul : X → X → X
  field unit : X
  prop assoc : ∀ a b c : X, mul (mul a b) c = mul a (mul b c)
  def square (x : X) : X := self.mul x x
  def cube (x : X) : X := self.mul (self.square x) x
  lemma square_def (x : X) : square x = mul x x := rfl
  static def trivial : TraitMagma Unit := { mul := fun _ _ => (), unit := (), assoc := fun _ _ _ => rfl }
  -- trait 自身の型の値を、明示の引数に取る。
  def pick (other : TraitMagma X) (x : X) : X := other.mul x self.unit
  def usesPick (other : TraitMagma X) : X := self.pick other self.unit
  def pickD (other : TraitMagma X) (x : X) : { y : X // y = y } := ⟨other.mul x self.unit, deferred⟩
  def usesPickD (other : TraitMagma X) : X := (self.pickD other self.unit).val
  class Inner:
    field o : TraitMagma X
    def viaOuter : X := TraitMagma.self.pick self.o TraitMagma.self.unit

/-- info: @TraitMagma.square : {X : Type} → [self : TraitMagma X] → X → X -/
#guard_msgs in
#check @TraitMagma.square

instance : TraitMagma Nat := { mul := Nat.add, unit := 5, assoc := Nat.add_assoc }
-- instance から名前で呼ぶ。
example : TraitMagma.square (3 : Nat) = 6 := rfl
example : TraitMagma.cube (3 : Nat) = 9 := rfl
example (X : Type) [TraitMagma X] (x : X) : TraitMagma.square x = TraitMagma.mul x x :=
  TraitMagma.square_def x
-- 値を名前で受けて、ドットで呼ぶ。
example (X : Type) [m : TraitMagma X] (x : X) : m.square x = m.mul x x := rfl

abbrev traitAdd : TraitMagma Nat := inferInstance
abbrev traitMul : TraitMagma Nat := { mul := Nat.mul, unit := 7, assoc := Nat.mul_assoc }
-- self が traitAdd、other が traitMul のとき、other.mul x self.unit は x * 5 である。
example : traitAdd.pick traitMul 2 = 10 := rfl
example : traitAdd.usesPick traitMul = 25 := rfl
example : TraitMagma.usesPickD (self := traitAdd) traitMul = 25 := rfl
provide TraitMagma.pickD.h_1 := fun _ _ => rfl
example : (provided TraitMagma.usesPickD) (self := traitAdd) traitMul = 25 := rfl
example (i : traitAdd.Inner) : i.viaOuter = i.o.mul 5 5 := rfl

-- ObjectClass の class が trait を実装する。本体では、実装が既存の instance より優先される。
class TraitNatMagma implements TraitMagma Nat:
  field k : Nat
  override def mul (a b : Nat) : Nat := a + b + self.k
  override def unit : Nat := 0
  override lemma assoc (a b c : Nat) : mul (mul a b) c = mul a (mul b c) := by
    show a + b + self.k + c + self.k = a + (b + c + self.k) + self.k
    omega
  def sq (x : Nat) : Nat := TraitMagma.square x
example (c : TraitNatMagma) : c.sq 1 = 2 + c.k := rfl

-- trait が型クラスを実装する（Lean の extends にあたる）。実装は instance として登録される。
open CategoryTheory in
trait TraitPointed (J : Type) implements Category.{0} J:
  override field Hom : J → J → Type
  override field id : (a : J) → Hom a a
  override field comp : {a b c : J} → Hom a b → Hom b c → Hom a c
  override prop id_comp : ∀ {a b : J} (f : Hom a b), comp (id a) f = f
  override prop comp_id : ∀ {a b : J} (f : Hom a b), comp f (id b) = f
  override prop assoc : ∀ {a b c d : J} (f : Hom a b) (g : Hom b c) (h : Hom c d),
      comp (comp f g) h = comp f (comp g h)
  field point : J
  def loop : point ⟶ point := 𝟙 self.point

section
open CategoryTheory
example (J : Type) [TraitPointed J] {a b : J} (f : a ⟶ b) : 𝟙 a ≫ f = f := Category.id_comp f
-- 既にある圏から作る。取り出した圏は、元の圏と定義上一致する。
abbrev TraitPointed.ofCategory (J : Type) [C : Category.{0} J] (p : J) : TraitPointed J :=
  { C with point := p }
example (J : Type) [C : Category.{0} J] (p : J) :
    @TraitPointed.toCategory J (TraitPointed.ofCategory J p) = C := rfl
example (J : Type) [Category.{0} J] (p : J) (f : p ⟶ p) :
    f ≫ @TraitPointed.loop J (TraitPointed.ofCategory J p) = f := Category.comp_id f

-- 宇宙多相の trait。
universe traitV traitU
trait TraitPointedU (J : Type traitU) implements Category.{traitV} J:
  override field Hom : J → J → Type traitV
  override field id : (a : J) → Hom a a
  override field comp : {a b c : J} → Hom a b → Hom b c → Hom a c
  override prop id_comp : ∀ {a b : J} (f : Hom a b), comp (id a) f = f
  override prop comp_id : ∀ {a b : J} (f : Hom a b), comp f (id b) = f
  override prop assoc : ∀ {a b c d : J} (f : Hom a b) (g : Hom b c) (h : Hom c d),
      comp (comp f g) h = comp f (comp g h)
  field point : J
example (J : Type traitU) [C : Category.{traitV} J] (p : J) :
    @TraitPointedU.toCategory J { C with point := p } = C := rfl

-- 型クラスを引数に取る trait。
trait TraitBased (J : Type) [Category.{0} J]:
  field point : J
  def loop : point ⟶ point := 𝟙 self.point
example (J : Type) [Category.{0} J] [TraitBased J] : (TraitBased.point : J) ⟶ TraitBased.point :=
  TraitBased.loop

-- 法則を省いた実装も instance として働く。使う宣言は、証明責務を引き継ぐ。
trait TraitDiscrete (J : Type) implements Category.{0} J:
  field tag : J
  override def Hom (a b : J) : Type := PLift (a = b)
  override def id (a : J) : Hom a a := ⟨rfl⟩
  override def comp {a b c : J} (f : Hom a b) (g : Hom b c) : Hom a c := ⟨f.down.trans g.down⟩
  def twice {a : J} (f : a ⟶ a) : a ⟶ a := f ≫ f
theorem TraitDiscrete.id_twice (J : Type) [TraitDiscrete J] (a : J) : 𝟙 a ≫ 𝟙 a = 𝟙 a :=
  Category.id_comp _
provide TraitDiscrete.toCategory.id_comp := by intros; rfl
provide TraitDiscrete.toCategory.comp_id := by intros; rfl
provide TraitDiscrete.toCategory.assoc := by intros; rfl
example (J : Type) [TraitDiscrete J] (a : J) : 𝟙 a ≫ 𝟙 a = 𝟙 a := Category.id_comp _
example (J : Type) [TraitDiscrete J] (a : J) : 𝟙 a ≫ 𝟙 a = 𝟙 a := TraitDiscrete.id_twice J a
-- provided の値は、残りの引数をすべて型に残すので、暗黙の引数は名前で渡す。
example (J : Type) [TraitDiscrete J] : Category.{0} J :=
  (provided TraitDiscrete.toCategory) (J := J)
end

-- trait の引数が実装する型から決まらないとき、実装は値だけができ、instance としては登録されない。
-- 本体では、位置より後で instance として働く。
trait TraitShifted (n : Nat) implements TraitMagma Nat:
  override def mul (a b : Nat) : Nat := a + b + n
  override def unit : Nat := 0
  override lemma assoc (a b c : Nat) : mul (mul a b) c = mul a (mul b c) := by
    show a + b + n + c + n = a + (b + c + n) + n
    omega
  def sq (x : Nat) : Nat := TraitMagma.square x
example [TraitShifted 2] : TraitShifted.sq (n := 2) 1 = 4 := rfl
example [TraitShifted 2] : (TraitShifted.toTraitMagma (n := 2)).mul 1 1 = 4 := rfl
-- クラスの外では、既存の instance（加法）が使われる。
example [TraitShifted 2] : TraitMagma.mul (1 : Nat) 1 = 2 := rfl

-- フィールドが命題だけの trait は、Prop に値をもつ型クラスになる。
trait TraitPositive (n : Nat):
  prop pos : 0 < n
  lemma ne_zero : n ≠ 0 := Nat.pos_iff_ne_zero.mp self.pos

/-- info: TraitPositive : ℕ → Prop -/
#guard_msgs in
#check @TraitPositive
instance : TraitPositive 1 := { pos := by decide }
example : (1 : Nat) ≠ 0 := TraitPositive.ne_zero

-- private は trait でも同じように効く。
trait TraitSecret (X : Type):
  field x0 : X
  private def hidden : X := self.x0
  def shown : X := self.hidden

/--
error: 'ObjectClassTests.TraitSecret.hidden' is private in class 'ObjectClassTests.TraitSecret' and cannot be used in class 'ObjectClassTests.TraitPeek'
-/
#guard_msgs in
class TraitPeek (X : Type) [TraitSecret X]:
  def bad : X := TraitSecret.hidden

-- 内部の trait：外側を参照しないもの、外側のメンバーを取り込むもの、外側の値を引数に取るもの。
class TraitSpace:
  field Point : Type
  field origin : Point
  trait Plain (X : Type):
    field pt : X
    def twice : X × X := (self.pt, self.pt)
  trait Marked:
    field mark : Point
    def pair : Point × Point := (self.mark, TraitSpace.self.origin)
    prop distinct : mark ≠ origin
  def whole : TraitSpace := self
  trait Owned:
    field p : Point
    def owner : TraitSpace := TraitSpace.self.whole
  private trait Hidden:
    field h : Point
  def usesMarked [m : Marked] : Point × Point := m.pair

instance : TraitSpace.Plain Nat := { pt := 3 }
example : TraitSpace.Plain.twice (X := Nat) = (3, 3) := rfl
abbrev traitSpace : TraitSpace := { Point := Nat, origin := 0 }
instance : traitSpace.Marked := { mark := 1, distinct := by decide }
example : traitSpace.usesMarked = (1, 0) := rfl
example (s : TraitSpace) [m : s.Marked] : s.Point × s.Point := m.pair
instance : traitSpace.Owned := { p := 2 }
example : TraitSpace.Owned.Class.owner («TraitSpace.self» := traitSpace) = traitSpace := rfl

/--
error: class 'ObjectClassTests.TraitSpace.Hidden' is private in class 'ObjectClassTests.TraitSpace' and cannot be used in class 'ObjectClassTests.TraitOther'
-/
#guard_msgs in
class TraitOther:
  def bad (s : TraitSpace) (x : s.Hidden) : s.Point := x.h

-- trait の中の trait と class。
trait TraitOuter (X : Type):
  field base : X
  trait Sub:
    field extra : X
    def both : X × X := (TraitOuter.self.base, self.extra)
  class Data:
    field d : X
    def withBase : X × X := (TraitOuter.self.base, self.d)

example (X : Type) [TraitOuter X] [m : TraitOuter.Sub (X := X)] : X × X := m.both
instance : TraitOuter Nat := { base := 1 }
instance : TraitOuter.Sub (X := Nat) := { extra := 2 }
example : (inferInstance : TraitOuter.Sub (X := Nat)).both = (1, 2) := rfl

/-- info: @TraitOuter.Sub.Class.both : {X : Type} → {base : X} → [self : TraitOuter.Sub.Class X base] → X × X -/
#guard_msgs in
#check @TraitOuter.Sub.Class.both
/-- info: @TraitOuter.Data.Class.withBase : {X : Type} → {base : X} → TraitOuter.Data.Class X base → X × X -/
#guard_msgs in
#check @TraitOuter.Data.Class.withBase

/-! ## instance def：その位置より後で instance として働くメソッド -/

class InstMag (X : Type) where
  mul : X → X → X
class InstFam (X : Type) (n : Nat) where
  val : X
class InstPos (n : Nat) : Prop where
  pos : 0 < n
def instNeedsPos (n : Nat) [InstPos n] : Nat := n

-- 後のメソッド、lemma、prop の型と本体で、instance として働く。
class InstBasic (X : Type):
  field op : X → X → X
  instance def mag : InstMag X := { mul := self.op }
  def sq (x : X) : X := InstMag.mul x x
  lemma sq_def (x : X) : sq x = op x x := rfl
  prop comm : ∀ x y : X, InstMag.mul x y = InstMag.mul y x
example (a : InstBasic Nat) : a.sq 2 = a.op 2 2 := rfl

-- 明示の引数と instance の引数を取れる。
class InstFamily (X : Type):
  field base : X
  instance def fam (n : Nat) [InstPos n] : InstFam X n := { val := self.base }
  def at3 [InstPos 3] : X := InstFam.val 3
example (a : InstFamily Nat) [InstPos 3] : a.at3 = a.base := rfl

-- instance lemma：命題の型クラス。
class InstLemma:
  field n : Nat
  prop pos : 0 < n
  instance lemma isPos : InstPos n := ⟨self.pos⟩
  def use : Nat := instNeedsPos self.n
example (a : InstLemma) : a.use = a.n := rfl

-- 内部クラスでも働く。内部クラスにも、private にも書ける。
class InstOuter (X : Type):
  field op : X → X → X
  private instance def mag : InstMag X := { mul := self.op }
  class Inner:
    field pt : X
    def sq : X := InstMag.mul self.pt self.pt
    instance def fam (n : Nat) : InstFam X n := { val := self.pt }
    def at3 : X := InstFam.val 3
example (a : InstOuter Nat) (i : a.Inner) : i.sq = a.op i.pt i.pt := rfl
example (a : InstOuter Nat) (i : a.Inner) : i.at3 = i.pt := rfl

-- trait では、クラスの外でも instance になる。
trait InstTrait (X : Type):
  field op : X → X → X
  instance def mag : InstMag X := { mul := self.op }
  def sq (x : X) : X := InstMag.mul x x
example (X : Type) [InstTrait X] (x : X) : InstMag.mul x x = InstTrait.sq x := rfl

-- class でも、型から self が決まれば、クラスの外で instance になる。
class InstCarrier:
  field X : Type
  field op : X → X → X
  instance def mag : InstMag X := { mul := self.op }
example (c : InstCarrier) (x : c.X) : c.X := InstMag.mul x x

-- 値をもたないクラスでは、self がないので、型が閉じていても（InstMag Nat）クラスの外で instance になる。
-- （fieldless でない今の動作では、型から self が決まらず、instance にならなかった。）
class InstClosed:
  instance def mag : InstMag Nat := ⟨Nat.add⟩
  def three : Nat := InstMag.mul 1 2
example : InstClosed.three = 3 := rfl
example : InstMag.mul 1 2 = 3 := rfl

-- 本体の後で作る実装 toX の型でも、instance として働く。
class InstNeedsMag (X : Type) [InstMag X] where
  two : X
class InstLaw (X : Type) : Prop where
  holds : ∀ x : X, x = x
class InstLate (X : Type) implements InstLaw X, InstNeedsMag X:
  field op : X → X → X
  field e : X
  instance def mag : InstMag X := { mul := self.op }
  override def two : X := InstMag.mul self.e self.e
  override lemma holds (x : X) : x = x := rfl
example (a : InstLate Nat) : a.toInstNeedsMag.two = a.op a.e a.e := rfl

-- instance を使うメンバーは、instance def の後に読む（書いた順によらない）。
class InstBefore (X : Type):
  field op : X → X → X
  def early (x : X) : X := InstMag.mul x x
  instance def mag : InstMag X := { mul := self.op }

example (X : Type) (c : InstBefore X) (x : X) : c.early x = c.op x x := rfl

-- 値が構造体の後で決まる instance def の後には、フィールドを置けない。
/--
error: フィールド later は、instance def fam の後には置けない（fam は、証明を後回しにしたか、クラスの値そのもの（self）を使うので、値が構造体の後で決まり、フィールドの型では使えない）。フィールド（field, prop）は fam より前に置く
-/
#guard_msgs in
class InstPostponed (X : Type):
  field base : X
  instance def fam : InstFam { x : X // x = x } 0 := { val := ⟨self.base, deferred⟩ }
  def get : X := (InstFam.val 0 : { x : X // x = x }).val
  field later : X

-- その後の内部クラスは、外側の値を引数に取る（instance を使っているかどうかを構文から決められない）。
class InstPostponedInner (X : Type):
  field base : X
  instance def fam : InstFam { x : X // x = x } 0 := { val := ⟨self.base, deferred⟩ }
  def get : X := (InstFam.val 0 : { x : X // x = x }).val
  class Inner:
    field pt : X
    def both : X × X := (self.pt, (InstFam.val 0 : { x : X // x = x }).val)
example (a : InstPostponedInner Nat) : a.get = a.base := rfl
example (a : InstPostponedInner Nat) (i : a.Inner) :
    i.both = (i.pt, a.base) := rfl
example (a : InstPostponedInner Nat) :
    a.Inner = InstPostponedInner.Inner.Class («InstPostponedInner.self» := a) := rfl

/-- error: instance def bad の型は、型クラスでなければならない -/
#guard_msgs in
class InstNotClass:
  instance def bad : Nat := 0

/--
error: instance def の引数は、(x : T) か [T] の形で書く（暗黙の引数 {x : T} は使えない。instance を探すときは、明示の引数も型から決まる）
-/
#guard_msgs in
class InstImplicit (X : Type):
  field base : X
  instance def fam {n : Nat} : InstFam X n := { val := self.base }

/-- error: instance は、def と lemma にだけ付けられる（フィールドには付けられない） -/
#guard_msgs in
class InstField:
  instance field x : InstMag Nat

/-- error: instance は、def と lemma にだけ付けられる（static def には付けられない） -/
#guard_msgs in
class InstStatic:
  instance static def x : InstMag Nat := ⟨Nat.add⟩

/--
error: instance と override は、同時には付けられない（型クラスのフィールドの実装は、implements の型の実装 toX として instance になる）
-/
#guard_msgs in
class InstOverride implements InstMag Nat:
  instance override def mul (a b : Nat) : Nat := a + b

-- Lean 標準の class ... where も引き続き使える。
class Native where
  value : Nat

/-! ## fill：証明をその場で埋める -/

-- 証明は、このファイルが import する ObjectClassTests/Fills.lean に `fill 名前 := 証明` で書いてある。
-- fill のある位置では、その証明をその場で検査して使い、証明責務を作らない。

namespace FillTests

class Mag (X : Type) where
  mul : X → X → X
  comm : ∀ a b, mul a b = mul b a
def Mag.Pair (X : Type) [Mag X] : Type := X × X

-- implements で省いた法則を fill で埋める。証明責務がないので、実装 toMag の後にフィールドを置ける。
class C implements Mag Nat:
  override def mul (a b : Nat) : Nat := a + b
  field pair : Mag.Pair Nat

/-- info: C.toMag : C → Mag ℕ -/
#guard_msgs in #check @C.toMag
/-- info: 'ObjectClassTests.FillTests.C.toMag' does not depend on any axioms -/
#guard_msgs in #print axioms C.toMag
/-- info: 'ObjectClassTests.FillTests.C.toMag._impl' does not depend on any axioms -/
#guard_msgs in #print axioms C.toMag._impl
/-- info: 'ObjectClassTests.FillTests.C' does not depend on any axioms -/
#guard_msgs in #print axioms C
example : C := { pair := (1, 2) }
example (c : C) : c.toMag.mul 2 3 = 5 := rfl

-- deferred を含む def と lemma を fill で埋め、後のフィールドの型で使う。
class B:
  field base : Nat
  def least : {n : Nat // self.base ≤ n} := ⟨self.base, deferred le⟩
  lemma least_pos : 0 < self.least.val + 1 := deferred
  def double : Nat := self.base + self.base
  lemma double_even : self.double % 2 = 0 := deferred
  field tag : Fin (least.val + 1)
  prop uses : (⟨0, least_pos⟩ : Fin (least.val + 1)) = ⟨0, least_pos⟩
  prop even : double % 2 = 0

/-- info: B.least : (self : B) → { n // self.base ≤ n } -/
#guard_msgs in #check @B.least
/-- info: B.double_even : ∀ (self : B), self.double % 2 = 0 -/
#guard_msgs in #check @B.double_even
/-- info: 'ObjectClassTests.FillTests.B.least' does not depend on any axioms -/
#guard_msgs in #print axioms B.least
/-- info: 'ObjectClassTests.FillTests.B.double_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms B.double_even
example : B := { base := 3, tag := ⟨2, by decide⟩, uses := rfl, even := by decide }

-- `, ..` で省いた命題のフィールドを fill で埋める。
structure Bounded where
  val : Nat
  pos : 0 < val
  small : val < 100

class E:
  field k : Nat
  def bound : Bounded := { val := 5, .. }
  field arr : Fin bound.val

/-- info: E.bound : E → Bounded -/
#guard_msgs in #check @E.bound
/-- info: 'ObjectClassTests.FillTests.E.bound' does not depend on any axioms -/
#guard_msgs in #print axioms E.bound
example : E := { k := 0, arr := ⟨4, by decide⟩ }

-- 一つのメンバーに `..` の構造体が二つあれば、省いたフィールドは、それぞれの構造体のもの。
structure Pos1 where
  a : Nat
  pa : 0 < a
structure Pos2 where
  b : Nat
  pb : b < 10
class E2:
  def both : Pos1 × Pos2 := ({ a := 1, .. }, { b := 2, .. })
  field w : Fin both.2.b

/-- info: 'ObjectClassTests.FillTests.E2.both' does not depend on any axioms -/
#guard_msgs in #print axioms E2.both

-- 内部クラス（外側を取り込まないものと、取り込むもの）と trait。
-- 外側を取り込む内部クラスの構造体は C.D.Class だが、fill のキーは C.D.m と C.D.Class.m のどちらでもよい。
class Outer:
  field n : Nat
  class Inner:
    field m : Nat
    lemma m_add : self.m + 0 = self.m := deferred
    prop uses : m_add = m_add
  class Cap:
    field m : Nat
    lemma both : Outer.self.n + self.m = self.m + Outer.self.n := deferred
    lemma both' : Outer.self.n + self.m = self.m + Outer.self.n := deferred
    prop uses : both = both'

/-- info: Outer.Inner.m_add : ∀ (self : Outer.Inner), self.m + 0 = self.m -/
#guard_msgs in #check @Outer.Inner.m_add
/-- info: 'ObjectClassTests.FillTests.Outer.Inner.m_add' does not depend on any axioms -/
#guard_msgs in #print axioms Outer.Inner.m_add
/-- info: 'ObjectClassTests.FillTests.Outer.Cap.Class.both' does not depend on any axioms -/
#guard_msgs in #print axioms Outer.Cap.Class.both
/-- info: 'ObjectClassTests.FillTests.Outer.Cap.Class.both'' does not depend on any axioms -/
#guard_msgs in #print axioms Outer.Cap.Class.both'

trait T implements Mag Bool:
  override def mul (a b : Bool) : Bool := a && b
  field pair : Mag.Pair Bool

/-- info: @T.toMag : [self : T] → Mag Bool -/
#guard_msgs in #check @T.toMag
/-- info: 'ObjectClassTests.FillTests.T.toMag' does not depend on any axioms -/
#guard_msgs in #print axioms T.toMag

-- fill の証明は、メソッドの本体と同じ書き方で書く。先行メンバーは self.x で使い、名前 x で展開できる。
-- 完成した実装 toMag は、後のメンバーの証明で instance として使える。
class F implements Mag Nat:
  override def mul (a b : Nat) : Nat := a + b
  def twice (a : Nat) : Nat := self.mul a a
  lemma twice_eq (a : Nat) : self.twice a = a + a := deferred
  lemma twice_eq' (a : Nat) : self.twice a = a + a := deferred
  lemma inst_eq (a : Nat) : Mag.mul a a = self.twice a := deferred
  lemma comm_use (a b : Nat) : Mag.mul a b = Mag.mul b a := deferred
  field w : Fin (self.twice 1 + 1)

/-- info: 'ObjectClassTests.FillTests.F.twice_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms F.twice_eq
/-- info: 'ObjectClassTests.FillTests.F.comm_use' does not depend on any axioms -/
#guard_msgs in #print axioms F.comm_use

-- 証明のファイルで open した名前空間の補題と、証明のファイルで定義した tactic のマクロ。static lemma も埋められる。
class G:
  field k : Nat
  lemma zero_add : 0 + self.k = self.k := deferred
  static lemma st (n : Nat) : n + 0 = n := deferred
  prop uses : zero_add = zero_add

/-- info: 'ObjectClassTests.FillTests.G.zero_add' does not depend on any axioms -/
#guard_msgs in #print axioms G.zero_add
/-- info: 'ObjectClassTests.FillTests.G.st' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms G.st

-- override を一つもしない implements（実装 toLaw は本体の後で作る）。
structure Law where
  ok : 1 + 1 = 2
class Lw implements Law:
  field k : Nat

/-- info: Lw.toLaw : ∀ (self : Lw), Law -/
#guard_msgs in #check @Lw.toLaw
/-- info: 'ObjectClassTests.FillTests.Lw.toLaw' does not depend on any axioms -/
#guard_msgs in #print axioms Lw.toLaw

-- fill の中の裸の名前 twice は、証明のファイルで見える大域の定数 Shadow.twice ではなく、メンバー twice を指す。
-- （Shadow.twice は公理なので、それを指せば、公理の一覧に出る。）
structure HasTwice where
  twice : Nat → Nat
  twice_eq : ∀ n, twice n = n + n
class W implements HasTwice:
  override def twice (n : Nat) : Nat := n + n
  lemma tw : self.twice 3 = 3 + 3 := deferred
  field after : Fin (twice 3)

/-- info: 'ObjectClassTests.FillTests.W.tw' depends on axioms: [propext] -/
#guard_msgs in #print axioms W.tw
/-- info: 'ObjectClassTests.FillTests.W.toHasTwice' depends on axioms: [propext] -/
#guard_msgs in #print axioms W.toHasTwice
-- 補助の定義の段でも、メンバーを指す。
/-- info: 'ObjectClassTests.FillTests.W.tw._impl' depends on axioms: [propext] -/
#guard_msgs in #print axioms W.tw._impl
/-- info: 'ObjectClassTests.FillTests.W.toHasTwice._impl' depends on axioms: [propext] -/
#guard_msgs in #print axioms W.toHasTwice._impl

-- fill が scoped な記法を使うときは、人が読むファイルでも同じ scope を開く。
section
open scoped Nt
class Q:
  field k : Nat
  lemma a : self.k + 0 = self.k := deferred
end

/-- info: 'ObjectClassTests.FillTests.Q.a' does not depend on any axioms -/
#guard_msgs in #print axioms Q.a

-- 名前のない穴は、出現順の h_1, h_2 で埋める（命題が違うので、番号が入れ替われば通らない）。
class Anon:
  def two : {n : Nat // 0 < n} × {n : Nat // n < 5} := (⟨1, deferred⟩, ⟨1, deferred⟩)
  field w : Fin two.2.1

/-- info: 'ObjectClassTests.FillTests.Anon.two' does not depend on any axioms -/
#guard_msgs in #print axioms Anon.two

-- fill がなければ、今までどおり証明責務になる。番号は fill のキーと同じ（h_1 が 0 < 1、h_2 が 1 < 5）。
class AnonP:
  def two : {n : Nat // 0 < n} × {n : Nat // n < 5} := (⟨1, deferred⟩, ⟨1, deferred⟩)
provide AnonP.two.h_1 := Nat.one_pos
provide AnonP.two.h_2 := by decide

-- 通らない証明は、人が読むファイルの対応する位置（implements の型、deferred の語、`..`）に、キーを添えて報告する。
/--
error: fill ObjectClassTests.FillTests.BadLaw.toMag.comm: Type mismatch
  rfl
has type
  ?m.6 = ?m.6
but is expected to have type
  mul✝ a b = mul✝ b a
-/
#guard_msgs in
class BadLaw implements Mag Nat:
  override def mul (a b : Nat) : Nat := a + b

/--
error: fill ObjectClassTests.FillTests.BadDeferred.pos.proof: omega could not prove the goal:
No usable constraints found. You may need to unfold definitions so `omega` can see linear arithmetic facts about `Nat` and `Int`, which may also involve multiplication, division, and modular remainder by constants.
-/
#guard_msgs in
class BadDeferred:
  field base : Nat
  lemma pos : 0 < self.base := deferred

/--
error: fill ObjectClassTests.FillTests.BadEllipsis.bound.small: Tactic `decide` proved that the proposition
  200 < 100
is false
-/
#guard_msgs in
class BadEllipsis:
  def bound : Bounded := { val := 200, .. }

-- クラスの名前で始まる fill が使われなければ、エラーにする。
/--
error: fill ObjectClassTests.FillTests.BadUnused.reel.proof は、クラス ObjectClassTests.FillTests.BadUnused のどの証明の穴にも使われなかった（名前の綴りと、証明を後回しにした位置を確かめる）
-/
#guard_msgs in
class BadUnused:
  lemma real : 1 = 1 := deferred

-- 一つのメンバーの `..` は、fill ですべて埋めるか、fill をまったく使わないかのどちらか。
/--
error: `..` で省いた命題のフィールドに fill がない：ObjectClassTests.FillTests.BadPartial.bound.small。一つのメンバーの `..` は、fill ですべて埋めるか、fill を使わずに provide で与える
-/
#guard_msgs in
class BadPartial:
  def bound : Bounded := { val := 5, .. }

-- クラスにほかのエラーがあれば、使われなかった fill（ここでは本体の後で作る実装 toLaw のもの）は報告しない。
/-- error: Unknown constant `Nat.NoSuchType` -/
#guard_msgs in
class BadStructure implements Law:
  field k : Nat.NoSuchType

-- tactic の中の名前のない穴は、作る順が出現順と合わないことがあるので、fill で埋めるなら名前を付ける。
/--
error: 名前のない deferred が tactic の中にあるので、番号 h_i が出現順と合わないことがある。fill で埋めるには、deferred に名前を付ける
-/
#guard_msgs in
class BadAnon:
  def two : {n : Nat // 0 < n} × {n : Nat // n < 5} := (⟨1, by exact deferred⟩, ⟨1, deferred⟩)

-- 同じキーの fill は二つ書けない。
/-- error: fill ObjectClassTests.FillTests.C.toMag.comm は、すでにある -/
#guard_msgs in
fill C.toMag.comm := fun a b => Nat.add_comm a b

end FillTests

/-! ## 順序：メンバーを書いた順によらずに読む -/

namespace Order

-- この節のクラスの多くはフィールドのないクラスで、実装 toX は大域の instance になる（Mag Nat なら、後のコード全体で
-- globalMag より優先される）。外の instance の値を確かめるテストは、テストごとに別の型クラスを使う。

class Mag (X : Type) where
  mul : X → X → X
instance globalMag : Mag Nat := ⟨Nat.add⟩

-- (a) クラスの外にも instance がある型の実装より前に、その instance を使うメンバーを書くと、エラーになる。
/--
error: メンバー early は、クラスの instance toMag より前に読むので、Mag Nat の instance に、クラスの外の instance を使う（toMag を使うと、結果が変わる）。toMag の型の override（mul）をすべて書いた後に書けば、クラスの instance を使う。外の instance を使いたいなら、instance を明示する
-/
#guard_msgs in
class A implements Mag Nat:
  def early : Nat := Mag.mul 2 3
  override def mul (a b : Nat) : Nat := a * b
  def late : Nat := Mag.mul 2 3

-- 後に書けば、クラスの instance を使う。
class A' implements Mag Nat:
  override def mul (a b : Nat) : Nat := a * b
  def late : Nat := Mag.mul 2 3
  def early : Nat := Mag.mul 2 3

example : A'.early = 6 := rfl

-- 外の instance を明示すれば、外の instance を使う。
class AExplicit implements Mag Nat:
  def early : Nat := globalMag.mul 2 3
  override def mul (a b : Nat) : Nat := a * b

example : AExplicit.early = 5 := rfl

-- 構造体の後で決まるメソッドと内部クラスは確かめないので、どちらの instance を使うかは書いた順で決まる。
-- （証明を後回しにしたメソッドは、構造体の後で決まる。）
class Mag5 (X : Type) where
  mul5 : X → X → X
instance globalMag5 : Mag5 Nat := ⟨Nat.add⟩

class Postponed implements Mag5 Nat:
  def early : { x : Nat // x = x } := ⟨Mag5.mul5 2 3, deferred⟩
  class Before:
    def v : { x : Nat // x = x } := ⟨Mag5.mul5 2 3, deferred⟩
  override def mul5 (a b : Nat) : Nat := a * b
  def late : { x : Nat // x = x } := ⟨Mag5.mul5 2 3, deferred⟩
  class After:
    def v : { x : Nat // x = x } := ⟨Mag5.mul5 2 3, deferred⟩

example : Postponed.early.val = 5 ∧ Postponed.late.val = 6 := ⟨rfl, rfl⟩
example : Postponed.Before.v.val = 5 ∧ Postponed.After.v.val = 6 := ⟨rfl, rfl⟩

-- クラスの外に instance がなければ、構造体の後で決まるメソッドと内部クラスは、書いた位置で読めないので、
-- 本体のすべての instance を使って読み直す（書いた順によらない）。
class Mag3 (X : Type) where
  mul3 : X → X → X

class PostponedOnly implements Mag3 Nat:
  def early : { x : Nat // x = x } := ⟨Mag3.mul3 2 3, deferred⟩
  class Before:
    def v : { x : Nat // x = x } := ⟨Mag3.mul3 2 3, deferred⟩
  override def mul3 (a b : Nat) : Nat := a * b

example : PostponedOnly.early.val = 6 := rfl
example : PostponedOnly.Before.v.val = 6 := rfl

-- (ii) 実装を作るのに使うメンバーは、外の instance を使ってよい。
class Mag6 (X : Type) where
  mul6 : X → X → X
instance globalMag6 : Mag6 Nat := ⟨Nat.add⟩

/--
info: objectclass.reorder: toMag6 の型 Mag6 Nat の instance は、toMag6 のほかにもある。読み直す：[]
-/
#guard_msgs in
set_option trace.objectclass.reorder true in
class Plus implements Mag6 Nat:
  override def mul6 (a b : Nat) : Nat := Mag6.mul6 a b + 1

example : Plus.toMag6.mul6 2 3 = 6 := rfl

-- (iii) クラスの外に instance がなければ、何も読み直さない。
class Mag2 (X : Type) where
  mul2 : X → X → X

/--
info: objectclass.reorder: toMag2 の型 Mag2 Nat の instance は、toMag2 のほかにない
-/
#guard_msgs in
set_option trace.objectclass.reorder true in
class NoOutside implements Mag2 Nat:
  def early : Nat := 1
  override def mul2 (a b : Nat) : Nat := a * b

-- (iv) 引数をもつ instance def は、引数を束縛して、外の instance があるかを確かめる。
instance globalFin (n : Nat) : Mag (Fin (n + 1)) := ⟨fun a _ => a⟩

/--
error: メンバー first は、クラスの instance magFin より前に読むので、Mag (Fin (n + 1)) の instance に、クラスの外の instance を使う（magFin を使うと、結果が変わる）。instance def magFin の後に書けば、クラスの instance を使う。外の instance を使いたいなら、instance を明示する
-/
#guard_msgs in
class WithArguments:
  field size : Nat
  def first (x : Fin (self.size + 1)) : Fin (self.size + 1) := Mag.mul x x
  instance def magFin (n : Nat) : Mag (Fin (n + 1)) := ⟨fun _ b => b⟩

-- (b) 型の中の名前は、後に書いたメンバーでも、そのメンバーを指す。
class B:
  field unit : id Nat
  def id (X : Type) : Type := X × X

/--
info: ObjectClassTests.Order.B.unit (self : B) :
  let id := B.id._impl;
  id ℕ
-/
#guard_msgs in
#check B.unit

-- クラスの外の同じ名前の定数は、_root_ か名前空間で修飾して書く（型の中でも本体の中でも）。
def succ (n : Nat) : Nat := n + 100

class Qualified:
  field a : _root_.id Nat
  field c : Fin (Order.succ 0)
  def b : Nat := _root_.id 3 + Order.succ 1
  def id (X : Type) : Type := X × X
  def succ (n : Nat) : Nat := n + 1

/-- info: ObjectClassTests.Order.Qualified.a (self : Qualified) : id ℕ -/
#guard_msgs in
#check Qualified.a

example : Qualified.b { a := (3 : Nat), c := ⟨0, by decide⟩ } = 104 := rfl

-- objectclass.reorder を切ると、書いた順に読む。後に書いたメンバーの名前は、クラスの外の定数を指す。
set_option objectclass.reorder false in
class B':
  field unit : id Nat
  def id (X : Type) : Type := X × X

/-- info: ObjectClassTests.Order.B'.unit (self : B') : id ℕ -/
#guard_msgs in
#check B'.unit

-- (c) 使う関係が輪になると、エラーになる。続けて、書いた順に読んだときのエラーも出る。
/--
error: メンバーが互いを待っていて、どの順でも読めない（f → g → f）。輪のどれかを、ほかを使わずに書く
---
error: Unknown identifier `g✝`
-/
#guard_msgs in
class Cycle:
  def f : Nat := self.g + 1
  def g : Nat := self.f + 1

-- (d) フィールドは読む順に並ぶ。⟨_, _⟩ もその順に書く。
class D:
  field b : Fin self.a
  field a : Nat

/--
info: ObjectClassTests.Order.D.mk (a : ℕ) (b : Fin a) : D
-/
#guard_msgs in
#check D.mk

example : D := ⟨3, ⟨0, by decide⟩⟩

-- (e) 法則を省いた実装を待って、その後に回ったフィールドは、規則 4 のエラーになる。
class MagC (X : Type) where
  mul : X → X → X
  comm : ∀ a b, mul a b = mul b a

/--
error: フィールド w は、法則を省いた実装 toMagC の後には置けない（toMagC は証明が要るので、値が構造体の後で決まり、フィールドの型では使えない）。フィールド（field, prop）は toMagC が決まる前に置く。フィールドの型で toMagC を使うには、実装するクラスを分け、その値をフィールドにもつクラスに書く
-/
#guard_msgs in
class E implements MagC Nat:
  field w : Fin (MagC.mul 2 3)
  override def mul (a b : Nat) : Nat := a + b

-- 省いた法則を fill で埋めれば、実装は構造体の前に決まるので、その後にフィールドを読める。
fill EF.toMagC.comm := fun a b => Nat.add_comm a b

class EF implements MagC Nat:
  field w : Fin (MagC.mul 2 3)
  override def mul (a b : Nat) : Nat := a + b

example (e : EF) : e.w.val < 5 := e.w.isLt

-- (f) fill の証明は、後に書いた prop を使える。
fill FF.toMagC.comm := self.symm

class FF implements MagC Nat:
  override def mul (a b : Nat) : Nat := a + b
  prop symm : ∀ a b : Nat, a + b = b + a

/-- info: 'ObjectClassTests.Order.FF.toMagC' does not depend on any axioms -/
#guard_msgs in
#print axioms FF.toMagC

-- (g) 並べ替えが要るクラスでも、エラーと警告は一度だけ出て、fill は使われたことになる。
fill G1.toMagC.comm := fun a b => Nat.add_comm a b

/-- warning: declaration uses `sorry` -/
#guard_msgs in
class G1 implements MagC Nat:
  field w : Fin (MagC.mul 2 3)
  lemma l : (1 : Nat) = 1 := sorry
  override def mul (a b : Nat) : Nat := a + b

example (g : G1) : g.w.val < 5 := g.w.isLt

-- （Mag2 Nat には、上の NoOutside の実装が大域の instance としてあるので、別の型クラスを使う。）
class MagG (X : Type) where
  mul2 : X → X → X

/-- warning: declaration uses `sorry` -/
#guard_msgs in
class G2 implements MagG Nat:
  field w : Fin (MagG.mul2 2 3)
  class Inner:
    field v : Fin G2.self.k
  def k : Nat := 4
  lemma l : (1 : Nat) = 1 := sorry
  override def mul2 (a b : Nat) : Nat := a + b

example (i : G2.Inner) : i.v.val < 4 := i.v.isLt

/--
warning: declaration uses `sorry`
---
error: Type mismatch
  "x"
has type
  String
but is expected to have type
  ℕ
-/
#guard_msgs in
class G3:
  field b : Fin n
  def n : Nat := self.a + 1
  lemma l : (1 : Nat) = 1 := sorry
  def bad : Nat := "x"
  field a : Nat

end Order

-- ## フィールドのないクラス
-- 本体に field も prop もない class は、値をもたない。構造体を作らず、メソッド、実装 toX、instance def は
-- self を取らない（クラスの引数は暗黙の引数のまま）。実装と instance def は、Lean が登録できる形なら instance になる。
namespace Fieldless
open CategoryTheory

def Disc (α : Type) : Type := α

class DiscCat (α : Type) [Inhabited α] implements Category.{0} (Disc α):
  override def Hom (a b : Disc α) : Type := PLift (a = b)
  override def id (a : Disc α) : Hom a a := ⟨rfl⟩
  override def comp {a b c : Disc α} (f : Hom a b) (g : Hom b c) : Hom a c :=
    ⟨f.down.trans g.down⟩
  -- id_comp は fill（ObjectClassTests/Fills.lean）、comp_id と assoc は省いて証明責務にする。
  private def base : Disc α := (default : α)
  def loop : base ⟶ base := 𝟙 self.base
  lemma loop_eq : loop = 𝟙 base := deferred
  instance def homInh (a : Disc α) : Inhabited (Hom a a) := ⟨self.id a⟩
  def anyHom (a : Disc α) : Hom a a := default
  static def twice (n : Nat) : Nat := n + n
  def twiceTwo : Nat := twice 2
  def four : { x : Nat // x = 4 } := ⟨self.twiceTwo, deferred⟩
  def fourAgain : { x : Nat // x = 4 } := { val := 4, .. }
  -- 外側の法則を省いた実装を使う内部クラス。外側の値は取らず、C.self.x は外側のメソッドの適用として読む。
  class Arrow:
    field source : Disc α
    field arrow : source ⟶ base
    def target : Disc α := DiscCat.self.base
    def again : source ⟶ base := self.arrow ≫ DiscCat.self.loop
    def baseExplicit : Disc α := @DiscCat.self.base
    -- 内部クラスのさらに内側からも、C.self.x と @C.self.x を使える。
    class Tip:
      field tipLoop : DiscCat.self.base ⟶ DiscCat.self.base
      def twiceLoop : DiscCat.self.base ⟶ DiscCat.self.base := self.tipLoop ≫ DiscCat.self.loop
      def tipBase : Disc α := @DiscCat.self.base
  def mkArrow : Arrow := { source := self.base, arrow := 𝟙 _ }
  -- 内部の trait。
  trait Pointed:
    field pt : Disc α
    def pair : Disc α × Disc α := (self.pt, DiscCat.self.base)
  -- フィールドのない内部クラスは、型を作らない。メソッドは DiscCat.Named.m になる。
  class Named:
    def baseTwice : Disc α × Disc α := (DiscCat.self.base, DiscCat.self.base)

-- 登録の行なしで instance が引ける（証明責務は、このファイルでは使える状態で読む）。
example : Category.{0} (Disc Nat) := inferInstance
example (a : Disc Nat) : Inhabited (DiscCat.Hom a a) := inferInstance
example (a : Disc Nat) : a ⟶ a := DiscCat.anyHom a
example : DiscCat.twice 3 = 6 := rfl
example : (DiscCat.mkArrow (α := Nat)).target = (default : Nat) := rfl
example : (DiscCat.mkArrow (α := Nat)).baseExplicit = (default : Nat) := rfl
example (t : (DiscCat.mkArrow (α := Nat)).Tip) : t.tipBase = (default : Nat) := rfl
example [p : DiscCat.Pointed (α := Nat)] : p.pair.2 = (default : Nat) := rfl
example : (DiscCat.Named.baseTwice (α := Nat)).1 = (default : Nat) := rfl

-- 宣言の型に self は現れない。
/--
info: @DiscCat.Hom : {α : Type} → [Inhabited α] → Disc α → Disc α → Type
-/
#guard_msgs (whitespace := lax) in
#check @DiscCat.Hom
/--
info: @DiscCat.toCategory : [DiscCat.toCategory.comp_id.Obligation] →
  [DiscCat.toCategory.assoc.Obligation] → {α : Type} → [Inhabited α] → Category.{0, 0} (Disc α)
-/
#guard_msgs (whitespace := lax) in
#check @DiscCat.toCategory
/--
info: @DiscCat.homInh : {α : Type} → [inst : Inhabited α] → (a : Disc α) → Inhabited (DiscCat.Hom a a)
-/
#guard_msgs (whitespace := lax) in
#check @DiscCat.homInh
/--
info: @DiscCat.loop_eq : ∀ [inst : DiscCat.toCategory.comp_id.Obligation] [inst_1 : DiscCat.toCategory.assoc.Obligation]
  [DiscCat.loop_eq.proof.Obligation] {α : Type} [inst_3 : Inhabited α], DiscCat.loop = 𝟙 DiscCat.base
-/
#guard_msgs (whitespace := lax) in
#check @DiscCat.loop_eq
/--
info: @DiscCat.Arrow : [DiscCat.toCategory.comp_id.Obligation] →
  [DiscCat.toCategory.assoc.Obligation] → {α : Type} → [Inhabited α] → Type
-/
#guard_msgs (whitespace := lax) in
#check @DiscCat.Arrow
/--
info: @DiscCat.Named.baseTwice : {α : Type} → [Inhabited α] → Disc α × Disc α
-/
#guard_msgs (whitespace := lax) in
#check @DiscCat.Named.baseTwice
/--
info: @DiscCat.toCategory.comp_id.Obligation.out : ∀ [self : DiscCat.toCategory.comp_id.Obligation] {α : Type}
  [inst : Inhabited α] {X Y : Disc α} (f : DiscCat.Hom X Y), DiscCat.comp f (DiscCat.id Y) = f
-/
#guard_msgs (whitespace := lax) in
#check @DiscCat.toCategory.comp_id.Obligation.out

provide DiscCat.toCategory.comp_id := fun _ => rfl
provide DiscCat.toCategory.assoc := fun _ _ _ => rfl
provide DiscCat.loop_eq.proof := rfl
provide DiscCat.four.h_1 := rfl
provide DiscCat.fourAgain.property := rfl

example (a : Disc Nat) (f : a ⟶ a) : f ≫ 𝟙 a = f := Category.comp_id f
example : DiscCat.loop (α := Nat) = 𝟙 _ := DiscCat.loop_eq
/--
info: @DiscCat.Arrow.Tip.Class.twiceLoop : [inst : DiscCat.toCategory.comp_id.Obligation] →
  [inst_1 : DiscCat.toCategory.assoc.Obligation] →
    {α : Type} → [inst_2 : Inhabited α] → DiscCat.Arrow.Tip.Class α → (DiscCat.base ⟶ DiscCat.base)
-/
#guard_msgs (whitespace := lax) in
#check @DiscCat.Arrow.Tip.Class.twiceLoop

-- 単独の self と、内部クラスの単独の C.self は使えない。
/-- error: self は使えない：フィールドのないクラスは値をもたない（メンバーは self.x と書く） -/
#guard_msgs in
class LoneSelf (α : Type):
  def me : α → α := fun a => a
  def bad : Nat := (fun (_ : Nat) => 0) self

/--
error: LoneOuter.self は使えない：フィールドのないクラスは値をもたない（メンバーは LoneOuter.self.x と書く）
-/
#guard_msgs in
class LoneOuter (α : Type):
  def me : α → α := fun a => a
  class Inner:
    field x : α
    def bad : Nat := (fun (_ : Nat) => 0) LoneOuter.self

-- objectclass.fieldless を切ると、今までどおり構造体を作り、メソッドは self を取る。
set_option objectclass.fieldless false in
class OldStyle (α : Type):
  def pair (a : α) : α × α := (a, a)

/--
info: @OldStyle.pair : {α : Type} → OldStyle α → α → α × α
-/
#guard_msgs (whitespace := lax) in
#check @OldStyle.pair

end Fieldless

end ObjectClassTests
