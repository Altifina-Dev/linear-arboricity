import LinearArboricity.DenseMoves

/-! Replacement preserves the total degree change for every vertex and
color. We prove the identity against an arbitrary integer-valued test. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

open Polygon

universe u

variable {E : Type*}

lemma arrows_sum [Fintype E] (A : Finset (Finset E)) (w : Arrow E → ℤ) :
    ∑ a ∈ arrows A, w a =
      (∑ e, (w (.inl (e, false, false)) + w (.inl (e, false, true)) +
        (w (.inl (e, true, false)) + w (.inl (e, true, true))))) +
      ((∑ e, w (.inr (.inl e, e))) + ∑ t ∈ A, ∑ e ∈ t, w (.inr (.inr t, e))) := by
  rw [arrows, sum_filter, Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_prod_type]
    simp [relevant]
    ring
  · rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    congr 1
    · simp [relevant, ValidRib]
    · rw [← sum_filter_of_ne (s := univ) (p := fun t => t ∈ A) (by
        intro t _ h
        by_contra ht
        exact h (by simp [relevant, ValidRib, ht]))]
      simp only [filter_mem_eq_inter, univ_inter]
      refine sum_congr rfl fun t ht => ?_
      simp only [relevant, ValidRib, ht, true_and, ← sum_filter, filter_mem_eq_inter, univ_inter]

lemma cycle_three_sum {t : Finset E} {g : E → E} (h : CycleThree t g) (f : E → ℤ) :
    ∑ e ∈ t, (f (g e) - f e) = 0 := by
  have he : t.image g = t := eq_of_subset_of_card_le
    (image_subset_iff.mpr h.inside) (card_image_iff.mpr h.bij).ge
  rw [sum_sub_distrib, sub_eq_zero, ← sum_image h.bij, he]

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ}
    {L : Fin q → SimpleGraph V} {r : Fin q → V → ℕ} {f : Frame U q n}
    {B : Book L r} {μ δ : ℝ} {ω : Placement n} {P : Finset (Cell n)}

def delta (p : V → Fin q → ℤ) (a : Change V q) :=
  p a.vertex a.toColor - p a.vertex a.fromColor

theorem Plan.net (D : Plan f ω P B m μ δ) (R : Rotor D.polygons)
    (z : Triple (Requests L r) → Label n) (p : V → Fin q → ℤ) :
    ∑ a ∈ arrows D.polygons, delta p (D.changeAt R z a) =
      ∑ e : Requests L r, (p e.1 (B.dest e) - p e.1 (source e)) := by
  rw [arrows_sum]
  have hzero : (∑ t ∈ D.polygons, ∑ e ∈ t, delta p (D.changeAt R z (.inr (.inr t, e)))) = 0 :=
    sum_eq_zero fun t ht => cycle_three_sum (R.cyclic t ht)
      (fun e => p (f.place 0 (z (.inr t))) (D.color e))
  rw [hzero, add_zero, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    ← Equiv.sum_comp D.cycle.next.symm
      (fun e => delta p (D.changeAt R z (.inl (e, true, true)))),
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp only [delta, changeAt, finish, Equiv.apply_symm_apply]
  ring

end LinearArboricity.Dense.Template
