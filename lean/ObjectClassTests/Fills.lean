import ObjectClass

/-!
# 節「fill：証明をその場で埋める」の証明のファイル

`ObjectClassTests.lean` がこのモジュールを import し、クラスを処理するときに、証明の穴の位置でここの証明を検査する。
誤りを確かめるための、通らない証明と綴りを間違えた fill も含む（`Bad` で始まるクラスのもの）。
-/

-- このファイルは Mathlib を import しないので、tactic の linter を止める set_option は要らない
-- （Mathlib を import する証明のファイルでは要る。references/syntax.md の節「fill」）。

namespace ObjectClassTests.FillTests

/-- クラスに触れない補助の補題。fill の中の名前は、fill を書いた場所で解決しておく。 -/
theorem add_comm' (a b : Nat) : a + b = b + a := Nat.add_comm a b

-- implements で省いた法則
fill C.toMag.comm := fun a b => add_comm' a b

-- deferred を含む def と lemma
fill B.least.le := Nat.le_refl self.base
fill B.least_pos.proof := Nat.succ_pos _
fill B.double_even.proof := by show (self.base + self.base) % 2 = 0; omega

-- `, ..` で省いた命題のフィールド
fill E.bound.pos := by decide
fill E.bound.small := by decide

-- 内部クラス（外側を取り込むものと、取り込まないもの）と trait
fill Outer.Inner.m_add.proof := Nat.add_zero self.m
fill Outer.Cap.both.proof := Nat.add_comm Outer.self.n self.m
fill Outer.Cap.Class.both'.proof := Nat.add_comm Outer.self.n self.m
fill T.toMag.comm := fun a b => Bool.and_comm a b

-- 先行メンバーの展開と、完成した instance の使用
fill F.toMag.comm := fun a b => Nat.add_comm a b
fill F.twice_eq.proof := by simp only [twice, mul]
fill F.inst_eq.proof := rfl
fill F.comm_use.proof := Mag.comm a b
fill F.twice_eq'.proof := by show self.mul a a = a + a; rfl

-- 証明のファイルの open でだけ見える補題
namespace Hidden
theorem zero_add' (n : Nat) : 0 + n = n := Nat.zero_add n
end Hidden
section
open Hidden
fill G.zero_add.proof := zero_add' self.k
end

-- 証明のファイルで定義した tactic のマクロと、static lemma
macro "fill_omega" : tactic => `(tactic| omega)
fill G.st.proof := by fill_omega

-- override を一つもしない implements（実装は本体の後で作る）
fill Lw.toLaw.ok := rfl

-- メンバーと同じ名前の大域の定数。fill の twice は、メンバー W.twice を指す。
namespace Shadow
axiom twice : (3 : Nat) + 3 = 6
end Shadow
section
open Shadow
fill W.tw.proof := by simp only [twice]
fill W.toHasTwice.twice_eq := by intro n; simp only [twice]
end

-- 一つのメンバーに `..` の構造体が二つ
fill E2.both.pa := by decide
fill E2.both.pb := by decide

-- scoped な記法。人が読むファイルでも同じ scope を開く。
namespace Nt
scoped notation "⟪" x "⟫" => x + 0
end Nt
section
open scoped Nt
fill Q.a.proof := (rfl : ⟪self.k⟫ = self.k)
end

-- 名前のない穴は、出現順の h_1, h_2 で埋める
fill Anon.two.h_1 := Nat.one_pos
fill Anon.two.h_2 := by decide

/-! 誤りの検査に使う fill -/

-- 通らない証明（法則、deferred、`, ..`）
fill BadLaw.toMag.comm := fun a b => rfl
fill BadDeferred.pos.proof := by omega
fill BadEllipsis.bound.small := by decide
fill BadEllipsis.bound.pos := by decide

-- 使われない fill（正しくは BadUnused.real.proof）
fill BadUnused.reel.proof := rfl

-- `..` で省いた命題の一部にだけ fill がある（small がない）
fill BadPartial.bound.pos := by decide

-- 構造体の宣言が失敗するクラスの fill。使われないが、エラーは構造体の誤りだけにする。
fill BadStructure.toLaw.ok := rfl

-- tactic の中の名前のない穴
fill BadAnon.two.h_1 := Nat.one_pos

end ObjectClassTests.FillTests

-- フィールドのないクラス（ObjectClassTests.lean の節「フィールドのないクラス」）
namespace ObjectClassTests.Fieldless

fill DiscCat.toCategory.id_comp := fun f => rfl

end ObjectClassTests.Fieldless
