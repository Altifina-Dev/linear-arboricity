import LinearArboricity.BodyWeights
import LinearArboricity.ClusterCore

/-! Small families of expanders and concentration of their degree shares. -/

open Finset SimpleGraph LinearArboricity.Scale
open scoped Classical

namespace LinearArboricity.Body
universe u

variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {d : ℕ}
    {A : Finset (SimpleGraph V)} {θ ε ρ : ℝ}

def Small (d : ℕ) (θ : ℝ) (A : Finset (SimpleGraph V)) : Prop :=
  total d A ≤ (1 + θ / 2) * d

lemma Family.small (f : Family G d A) (h : Ready d) (ht : θ ≤ 1) (hs : Small d θ A) :
    (A.card : ℝ) ≤ 2 * L2 d ^ 24 ∧
    ∑ J ∈ A, ((verts J).card : ℝ) ≤ 2 * L2 d ^ 12 * d := by
  have he : total d A ≤ 2 * d := hs.trans
    (mul_le_mul_of_nonneg_right (by linarith) h.dpos.le)
  constructor
  · have hb := sum_le_sum (s := A) (fun J hj => (f.expander J hj).lower h)
    have hh := hb.trans he
    rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (pow_pos h.pos _)] at hh
    exact (mul_le_mul_iff_left₀ h.dpos).mp (by linarith only [hh])
  · have hb := sum_le_sum (s := A) (fun J hj => (f.expander J hj).weight_le h)
    have hh := hb.trans he
    rw [← sum_div, div_le_iff₀ (pow_pos h.pos _)] at hh
    linarith only [hh]

lemma outside_bound (H : SimpleGraph V) (Y : Finset V) :
    ∑ v, H.degree v ≤ inc H Y + 2 * ∑ v ∈ Yᶜ, H.degree v := by
  have hd : Disjoint Y Yᶜ := disjoint_compl_right
  have he (v) : degIn H (Y ∪ Yᶜ) v = H.degree v := by simp [degIn]
  have hi := inc_union H hd
  have ht : inc H (Y ∪ Yᶜ) = ∑ v, H.degree v := by
    unfold inc between
    simp_rw [he, union_compl]
  have ho : ∑ v ∈ Yᶜ, H.degree v = between H Y Yᶜ + inc H Yᶜ := by
    rw [between_comm H Y]
    unfold inc between
    simp_rw [← he, deg_union H hd, sum_add_distrib]
  omega

lemma bound_internal (hs : H ≤ G) (Y : Finset V) :
    (inc H Y : ℝ) ≤ ∑ v ∈ Y, (degIn G Y v : ℝ) := by
  unfold inc between
  rw [Nat.cast_sum]
  refine sum_le_sum fun v _ => Nat.cast_le.mpr (card_le_card ?_)
  intro x hx
  obtain ⟨he, h⟩ := mem_inter.mp hx
  exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr (hs ((mem_neighborFinset _ _ _).mp he)), h⟩

lemma Family.mass_scaled (f : Family G d A) (h : Ready d) (Y : Finset V) :
    ((d : ℝ) - 1) * ∑ v ∈ Y, mass d A v = (∑ v ∈ Y, (aggregate A).degree v : ℕ) := by
  simp_rw [f.mass_eq, share]
  rw [← sum_div, mul_div_cancel₀ _ h.denom.ne', Nat.cast_sum]

lemma Family.inside (f : Family G d A) (h : Ready d) (hg : G ≤ H) (Y : Finset V) :
    ((d : ℝ) - 1) * (total d A - 2 * ∑ v ∈ Yᶜ, mass d A v) ≤
      ∑ v ∈ Y, (degIn H Y v : ℝ) := by
  refine le_trans ?_ (bound_internal (f.le.trans hg) Y)
  rw [← mass_total, mul_sub, mul_left_comm ((d : ℝ) - 1) 2,
    f.mass_scaled h, f.mass_scaled h]
  rw [sub_le_iff_le_add]
  exact_mod_cast outside_bound (aggregate A) Y

lemma concentration (f : V → ℝ) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) (he : 0 < ε)
    (hs : ∑ v, f v * (1 - f v) < ε ^ 2 * ∑ v, f v) :
    ∃ Y : Finset V, (1 - ε) * Y.card ≤ ∑ v, f v ∧
      ∑ v ∈ Yᶜ, f v < ε * ∑ v, f v := by
  let Y := univ.filter fun v => 1 - ε ≤ f v
  refine ⟨Y, ?_, ?_⟩
  · have hh : ∑ _v ∈ Y, (1 - ε) ≤ ∑ v, f v :=
      (sum_le_sum (s := Y) (g := f) fun v hv => (mem_filter.mp hv).2).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => (hf v).1)
    rw [sum_const, nsmul_eq_mul, mul_comm] at hh
    exact hh
  · apply (mul_lt_mul_iff_right₀ he).mp
    rw [mul_sum, ← mul_assoc, ← sq]
    refine lt_of_le_of_lt ?_ hs
    refine le_trans (sum_le_sum (s := Yᶜ) (g := fun v => f v * (1 - f v)) ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ =>
        mul_nonneg (hf v).1 (sub_nonneg.mpr (hf v).2))
    intro v hv
    have hh : ¬ 1 - ε ≤ f v := fun h =>
      mem_compl.mp hv (mem_filter.mpr ⟨mem_univ _, h⟩)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (hf v).1

end LinearArboricity.Body
