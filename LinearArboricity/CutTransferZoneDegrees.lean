import LinearArboricity.CutTransferZones
import LinearArboricity.CutTransferEndpoints

/-! The two switch sets and two endpoint sets give a small total load on each layer. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U I : Type*} [Fintype U] [Fintype I] [Nonempty U] {E : U → U → Prop}
    {ζ t : ℝ} {w : I → ℕ} {S : I → Finset U}

theorem reserve_degrees {A : Finset U} {c : ℝ} (ht : 0 < t) (hm : Mixing ζ)
    (ha : A ⊆ univ.biUnion S)
    (hg : ∀ i, GoodLayer E (ζ^50) t (1/ζ^4) (w i/(Fintype.card U : ℝ)) (S i))
    (hc : ∑ i, (w i : ℝ) ≤ c * Fintype.card U) (v : U) :
    ((A.filter fun u ↦ E u v).card : ℝ) ≤ c*t*(1+2*(1/ζ^4)) := by
  have hp := hm.pos
  have hs : (A.filter fun u ↦ E u v) ⊆ univ.biUnion
      (fun i ↦ (S i).filter fun u ↦ E u v) := by
    intro u hu
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp (ha (mem_filter.mp hu).1)
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hx, (mem_filter.mp hu).2⟩⟩
  refine le_trans (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  refine le_trans (sum_le_sum (fun i _ ↦ ((hg i).2 v).2)) ?_
  simp_rw [div_eq_mul_inv (w _ : ℝ) (Fintype.card U : ℝ)]
  rw [← sum_mul, ← sum_mul, ← sum_mul, ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (by positivity)).mpr hc) ht.le) (by positivity)

namespace Zones

variable {T : Zone ζ → Finset U} (a : Zones E ζ t T)

noncomputable def ends (T : Zone ζ → Finset U) : Finset U :=
  univ.biUnion fun i : Outer ↦ T (.inr i)

omit [Nonempty U] in
theorem swap (a : Zones E ζ t T) : Zones (fun v u ↦ E u v) ζ t T :=
  ⟨a.size, a.sep, a.outgoing, a.incoming⟩

include a

theorem few (hm : Mixing ζ) (ht : 0 < t) : FewStarts E (ends T) t ζ := by
  intro v
  have hp := hm.pos
  refine (reserve_degrees ht hm Subset.rfl (fun i ↦ a.incoming (.inr i))
    (hm.widths_outer _) v).trans ?_
  have hi : 1/ζ^4 ≤ 1/16 :=
    one_div_le_one_div_of_le (by norm_num) (hm.base.trans (le_self_pow₀
      (by linarith only [hm.base]) (by decide)))
  calc
    _ ≤ 4 / ζ^24 * t * (5/4) :=
      mul_le_mul_of_nonneg_left (by linarith only [hi]) (by positivity)
    _ = _ := by ring

omit [Nonempty U] in
theorem small (hm : Mixing ζ) {A : Finset U} (ha : A ⊆ univ.biUnion T) :
    (A.card : ℝ) ≤ 2/ζ^12 * Fintype.card U := by
  refine le_trans (Nat.cast_le.mpr ((card_le_card ha).trans card_biUnion_le)) ?_
  simp only [Nat.cast_sum, a.size]
  exact hm.widths_total _

theorem sparse (hm : Mixing ζ) (ht : 0 < t) {A : Finset U} (ha : A ⊆ univ.biUnion T) (v : U) :
    ((A.filter fun u ↦ E u v).card : ℝ) ≤ 3/ζ^12 * t := by
  have hp := hm.pos
  refine (reserve_degrees ht hm ha a.incoming (hm.widths_total _) v).trans ?_
  calc
    _ ≤ 2/ζ^12 * t * (3/2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hm.errors.1]) (by positivity)
    _ = _ := by ring

end Zones
end LinearArboricity.Cut
