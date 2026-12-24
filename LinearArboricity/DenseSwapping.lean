import LinearArboricity.DensePatch

/-! The two by two exchange and the two optional walk edges. A test
function on incidences makes the cancellation independent of the
choice of vertex or color. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} {U : Finset V} {q n : ℕ} {s : Pivot n}
    {f : Frame U q n} {ω : Placement n} {z : Label n} {g : Bool → Fin q}

namespace Pivot

noncomputable def swapPaint (s : Pivot n) (z : Label n) (f : Frame U q n) (ω : Placement n) :=
  f.paint ω s.1 (s.alt z)

noncomputable def swap (s : Pivot n) (z : Label n) (f : Frame U q n)
    (ω : Placement n) (g : Bool → Fin q) : Patch q n :=
  ⟨s.square z, fun t => if t = s.cross z false then g false
    else if t = s.cross z true then g true else s.swapPaint z f ω⟩

lemma swap_center (s : Pivot n) (z : Label n) (f : Frame U q n) (ω : Placement n)
    (g : Bool → Fin q) : (s.swap z f ω g).assign s = s.swapPaint z f ω := by
  simp [swap, (s.cross_ne z false).1.symm, (s.cross_ne z true).1.symm]

lemma swap_other (s : Pivot n) (z : Label n) (f : Frame U q n) (ω : Placement n)
    (g : Bool → Fin q) : (s.swap z f ω g).assign (s.other z) = s.swapPaint z f ω := by
  simp [swap, (s.cross_ne z false).2.symm, (s.cross_ne z true).2.symm]

lemma cross_ne_cross (h : s.row.1 ≠ z.1) (d : Bool) : s.cross z d ≠ s.cross z (!d) :=
  fun he => cross_distinct h d (congrArg id he)

lemma swap_cross (h : s.row.1 ≠ z.1) (d : Bool) :
    (s.swap z f ω g).assign (s.cross z d) = g d := by
  cases d
  · simp [swap]
  · have hh : s.cross z true ≠ s.cross z false := cross_ne_cross h true
    simp [swap, hh]

lemma sum_square (h : s.row.1 ≠ z.1) (w : Pivot n → ℤ) :
    ∑ t ∈ s.square z, w t = w s + (w (s.other z) + (w (s.cross z false) + w (s.cross z true))) := by
  have hh : s.cross z false ≠ s.cross z true := cross_ne_cross h false
  rw [square, sum_insert, sum_insert, sum_pair hh]
  · simp [(s.cross_ne z false).2.symm, (s.cross_ne z true).2.symm]
  · simp [(other_ne h).symm, (s.cross_ne z false).1.symm, (s.cross_ne z true).1.symm]

noncomputable def shift (s : Pivot n) (z : Label n) (f : Frame U q n) (ω : Placement n)
    (p : V → Fin q → ℤ) (d : Bool) (i : Fin q) :=
  (p (s.vertex f ω d) i - p (s.vertex f ω d) (s.paint f ω)) +
    (p ((s.other z).vertex f ω (!d)) i - p ((s.other z).vertex f ω (!d)) (s.paint f ω))

lemma shift_self (s : Pivot n) (z : Label n) (f : Frame U q n) (ω : Placement n)
    (p : V → Fin q → ℤ) (d : Bool) : s.shift z f ω p d (s.paint f ω) = 0 := by
  simp [shift]

lemma swap_effect (h : s.row.1 ≠ z.1) (p : V → Fin q → ℤ) :
    (s.swap z f ω g).effect f ω p =
      s.shift z f ω p false (g false) + s.shift z f ω p true (g true) := by
  have he (d) : (s.cross z d).paint f ω = s.swapPaint z f ω := rfl
  have hf : (s.other z).paint f ω = s.paint f ω := rfl
  have hx : (s.cross z true).vertex f ω false = (s.other z).vertex f ω false :=
    cross_end h _ _ true
  have hy : (s.cross z false).vertex f ω true = (s.other z).vertex f ω true :=
    cross_end h _ _ false
  rw [Patch.effect, show (s.swap z f ω g).domain = s.square z from rfl, sum_square h,
    swap_center, swap_other, swap_cross h, swap_cross h]
  simp only [gain, observe, shift, he, hf, Bool.not_false, Bool.not_true, hx, hy, cross_start h]
  ring

end Pivot

end LinearArboricity.Dense.Template
