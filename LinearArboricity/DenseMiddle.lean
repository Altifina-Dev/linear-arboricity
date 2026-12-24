import LinearArboricity.DenseProblem

/-! Common neighbors with small load for the short paths of v44 §5.1. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense

universe u

variable {V : Type u} [Fintype V] {H : SimpleGraph V} {q : ℕ} {U : Finset V}
  {T I : Fin q → Finset V} {p : Fin q → V → V} {γ : ℝ} {x y : V}

omit [Fintype V] in
lemma SparseSupports.size (hs : SparseSupports U T I γ) (i : Fin q) :
    ((T i ∪ I i).card : ℝ) ≤ 2 * γ ^ 2 * U.card := by
  have hc : ((T i ∪ I i).card : ℝ) ≤ ((T i).card : ℝ) + (I i).card := by
    exact_mod_cast card_union_le (T i) (I i)
  linarith only [hc, hs.small i, Nat.cast_nonneg (α := ℝ) (T i).card]

lemma Valid.total_load (hv : Valid H U T I p) (hc : Scale U q γ)
    (hs : SparseSupports U T I γ) :
    ∑ z ∈ U, (load T I z : ℝ) ≤ 2 * γ ^ 2 * U.card * U.card := by
  rw [← Nat.cast_sum, hv.load_sum, Nat.cast_sum]
  calc
    _ ≤ ∑ _ : Fin q, 2 * γ ^ 2 * U.card := sum_le_sum fun i _ => hs.size i
    _ = 2 * γ ^ 2 * U.card * q := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hc.q_upper) (by positivity)

lemma Valid.middle (hv : Valid H U T I p) (hc : Scale U q γ) (hs : SparseSupports U T I γ)
    (i : Fin q) (hx : x ∈ T i) (hy : y ∈ T i) :
    ∃ z, H.Adj x z ∧ H.Adj y z ∧ z ∉ T i ∪ I i ∧ (load T I z : ℝ) + 1 ≤ 5 * γ * U.card := by
  let B := (H.neighborFinset x ∩ H.neighborFinset y) \ (T i ∪ I i)
  have hsub (v) : H.neighborFinset v ⊆ U :=
    fun w hw => hv.confined ((H.mem_neighborFinset v w).mp hw).symm
  have hB : B ⊆ U := (sdiff_subset.trans inter_subset_left).trans (hsub x)
  have hcard : H.degree x + H.degree y ≤ U.card + (B.card + (T i ∪ I i).card) := by
    have hu := card_le_card (union_subset (hsub x) (hsub y))
    have he := card_union_add_card_inter (H.neighborFinset x) (H.neighborFinset y)
    have hd := card_le_card (show H.neighborFinset x ∩ H.neighborFinset y ⊆ B ∪ (T i ∪ I i)
      from fun v hv' => by
        by_cases h : v ∈ T i ∪ I i
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hv', h⟩))
    have := card_union_le B (T i ∪ I i)
    simp only [SimpleGraph.card_neighborFinset_eq_degree] at he
    omega
  have hcard' : (H.degree x : ℝ) + H.degree y ≤
      U.card + ((B.card : ℝ) + (T i ∪ I i).card) := by exact_mod_cast hcard
  have hb : (U.card : ℝ) ≤ 2 * B.card := by
    have hg : 22 * γ + 2 * γ ^ 2 ≤ 1 / 2 := by nlinarith only [hc.positive, hc.small]
    linarith only [hcard', hs.size i, hv.minimum hc hs (hv.terms i hx),
      hv.minimum hc hs (hv.terms i hy), mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg U.card)]
  have hn : (0 : ℝ) < U.card := by
    by_contra! h
    linarith only [hc.large, mul_nonpos_of_nonneg_of_nonpos hc.positive.le h]
  have hne : B.Nonempty := card_pos.mp (by
    exact_mod_cast (show (0 : ℝ) < B.card by linarith only [hn, hb]))
  obtain ⟨z, hz, hmin⟩ := exists_min_image B (load T I) hne
  obtain ⟨hadj, hout⟩ := mem_sdiff.mp hz
  obtain ⟨hxz, hyz⟩ := mem_inter.mp hadj
  refine ⟨z, (H.mem_neighborFinset x z).mp hxz, (H.mem_neighborFinset y z).mp hyz, hout, ?_⟩
  have hl : (B.card : ℝ) * load T I z ≤ 2 * γ ^ 2 * U.card * U.card := by
    calc
      _ = ∑ _ ∈ B, (load T I z : ℝ) := by simp
      _ ≤ ∑ w ∈ B, (load T I w : ℝ) := sum_le_sum fun w hw => by exact_mod_cast hmin w hw
      _ ≤ ∑ w ∈ U, (load T I w : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hB fun _ _ _ => Nat.cast_nonneg _
      _ ≤ _ := hv.total_load hc hs
  have hz' : (load T I z : ℝ) ≤ 4 * γ ^ 2 * U.card := by
    apply le_of_mul_le_mul_right _ hn
    linarith only [hl, mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (load T I z))]
  have hg : γ ^ 2 ≤ γ := by nlinarith only [hc.positive, hc.small]
  linarith only [hz', hc.large, mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg U.card)]

end LinearArboricity.Dense
