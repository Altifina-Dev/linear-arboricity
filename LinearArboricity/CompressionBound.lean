import LinearArboricity.CompressionChain

/-!
# Counting the edges at a compressed independent set

Use any integer r with t ≤ r². Among the small nested neighborhoods, at most
r have size greater than r. All remaining neighborhoods fit inside the
largest one of size at most r, so they contribute at most 2r edges per color.
-/

open scoped Classical
open Finset

namespace LinearArboricity

universe u

variable {V : Type u} [Fintype V] {G H L : SimpleGraph V} {I C : Finset V}
  {a r : ℕ}

theorem degIn_exchange (G : SimpleGraph V) (C M : Finset V) :
    ∑ x ∈ C, degIn G M x = ∑ y ∈ M, degIn G C y := by
  simp_rw [degIn_as_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by rw [SimpleGraph.adj_comm]

theorem IsLinearForest.incidence_le (h : IsLinearForest L) (S : Finset V) :
    ∑ x ∈ S, L.degree x ≤ S.card * 2 := by
  calc
    _ ≤ ∑ _x ∈ S, 2 := sum_le_sum fun x _ ↦ h.2 x
    _ = _ := by simp

theorem IsLinearForest.incidence_le_of_cover (h : IsLinearForest L) (M : Finset V)
    (hcov : ∀ x ∈ C, L.neighborFinset x ⊆ M) :
    ∑ x ∈ C, L.degree x ≤ M.card * 2 := by
  calc
    _ = ∑ x ∈ C, degIn L M x := by
      refine sum_congr rfl fun x hx ↦ ?_
      rw [degIn, inter_eq_left.mpr (hcov x hx), SimpleGraph.card_neighborFinset_eq_degree]
    _ = ∑ y ∈ M, degIn L C y := degIn_exchange L C M
    _ ≤ ∑ y ∈ M, L.degree y :=
      sum_le_sum fun _ _ ↦ card_le_card inter_subset_left
    _ ≤ _ := h.incidence_le M

theorem SmallChain.small_cover (h : SmallChain H I a) (hc : C ⊆ I)
    (ha : ∀ x ∈ C, 2 * H.degree x ≤ a) (hr : ∀ x ∈ C, H.degree x ≤ r) :
    ∃ M : Finset V, M.card ≤ r ∧ ∀ x ∈ C, H.neighborFinset x ⊆ M := by
  by_cases hn : C.Nonempty
  · obtain ⟨y, hy, hmax⟩ := C.exists_max_image (fun x ↦ H.degree x) hn
    refine ⟨H.neighborFinset y, hr y hy, fun x hx ↦ ?_⟩
    rcases h x (hc hx) (ha x hx) y (hc hy) (ha y hy) with hxy | hyx
    · exact hxy
    · rw [eq_of_subset_of_card_le hyx (hmax x hx)]
  · exact ⟨∅, by simp, fun x hx ↦ False.elim (hn ⟨x, hx⟩)⟩

theorem SmallChain.incidence_le (h : SmallChain H I a) (ha : 0 < a)
    (hr : ∑ x ∈ I, H.degree x ≤ r * r) (hle : L ≤ H) (hlin : IsLinearForest L) :
    ∑ x ∈ I, L.degree x ≤ 4 * (∑ x ∈ I, H.degree x) / a + 4 * r := by
  let S := I.filter (fun x ↦ 2 * H.degree x ≤ a)
  let A := I.filter (fun x ↦ ¬ 2 * H.degree x ≤ a)
  let B := S.filter (fun x ↦ ¬ H.degree x ≤ r)
  let C := S.filter (fun x ↦ H.degree x ≤ r)
  have hs : S ⊆ I := filter_subset _ _
  have hA : A.card * 2 ≤ 4 * (∑ x ∈ I, H.degree x) / a := by
    have hu : A.card * a ≤ 2 * (∑ x ∈ I, H.degree x) := by
      calc
        _ = ∑ _x ∈ A, a := by simp
        _ ≤ ∑ x ∈ A, 2 * H.degree x :=
          sum_le_sum fun _ hx ↦ (lt_of_not_ge (mem_filter.mp hx).2).le
        _ ≤ ∑ x ∈ I, 2 * H.degree x := sum_le_sum_of_subset (filter_subset _ _)
        _ = _ := (mul_sum _ _ _).symm
    rw [Nat.le_div_iff_mul_le ha]
    nlinarith only [hu]
  have hB : B.card ≤ r := by
    have hb : B.card * (r + 1) ≤ r * r := by
      calc
        _ = ∑ _x ∈ B, (r + 1) := by simp
        _ ≤ ∑ x ∈ B, H.degree x :=
          sum_le_sum fun _ hx ↦ lt_of_not_ge (mem_filter.mp hx).2
        _ ≤ ∑ x ∈ I, H.degree x := sum_le_sum_of_subset ((filter_subset _ _).trans hs)
        _ ≤ _ := hr
    by_contra! hbig
    have hprod := Nat.mul_le_mul_right (r + 1) (show r + 1 ≤ B.card from hbig)
    nlinarith only [hprod, hb]
  obtain ⟨M, hM, hcov⟩ := h.small_cover
    (C := C) ((filter_subset _ _).trans hs)
    (fun _ hx ↦ (mem_filter.mp (mem_filter.mp hx).1).2) (fun _ hx ↦
      show H.degree _ ≤ r from (mem_filter.mp hx).2)
  have hC : ∑ x ∈ C, L.degree x ≤ M.card * 2 := by
    refine hlin.incidence_le_of_cover M fun x hx y hy ↦ hcov x hx ?_
    exact (H.mem_neighborFinset x y).mpr (hle ((L.mem_neighborFinset x y).mp hy))
  have hAS : (∑ x ∈ S, L.degree x) + (∑ x ∈ A, L.degree x) = ∑ x ∈ I, L.degree x :=
    sum_filter_add_sum_filter_not _ _ _
  have hCB : (∑ x ∈ C, L.degree x) + (∑ x ∈ B, L.degree x) = ∑ x ∈ S, L.degree x :=
    sum_filter_add_sum_filter_not _ _ _
  have hLA := hlin.incidence_le A
  have hLB := hlin.incidence_le B
  omega

/-- Lemma 2.5 from the one-step reversal in Lemma 2.4. The estimate holds
for every integer upper bound r on the square root of the incidence count.
The division is integer division since the left side is an integer. -/
theorem compress_independent_of_reversal (hrev : Reversal V)
    (h : IndependentBound G I a) (ha : 0 < a) :
    ∃ H, CompressionResult G H I a ∧
      ∀ r : ℕ, (∑ x ∈ I, G.degree x) ≤ r * r →
        ∀ L ≤ H, IsLinearForest L →
          (∑ x ∈ I, L.degree x) ≤ 4 * (∑ x ∈ I, G.degree x) / a + 4 * r := by
  obtain ⟨H, hh, hchain⟩ := compress_to_chain hrev h
  refine ⟨H, hh, fun r hr L hle hlin ↦ ?_⟩
  rw [← hh.total] at hr ⊢
  exact hchain.incidence_le ha hr hle hlin

/-- Count the edges incident to an independent set by their outside ends.
Agreement outside that set consequently preserves the incidence count. -/
theorem AgreesOutside.incidence_eq (h : AgreesOutside I G H)
    (hg : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) (hh : ∀ x ∈ I, ∀ y ∈ I, ¬ H.Adj x y) :
    (∑ x ∈ I, G.degree x) = ∑ x ∈ I, H.degree x := by
  have count (K : SimpleGraph V) (hk : ∀ x ∈ I, ∀ y ∈ I, ¬ K.Adj x y) :
      ∑ x ∈ I, K.degree x = ∑ y ∈ Iᶜ, degIn K I y := by
    rw [degIn_exchange]
    refine sum_congr rfl fun x hx ↦ ?_
    have hsub : K.neighborFinset x ⊆ Iᶜ :=
      fun y hy ↦ mem_compl.mpr (fun hi ↦ hk x hx y hi ((K.mem_neighborFinset x y).mp hy))
    rw [degIn, inter_eq_left.mpr hsub, SimpleGraph.card_neighborFinset_eq_degree]
  rw [count G hg, count H hh]
  exact sum_congr rfl fun _ hy ↦ h.degIn_eq (mem_compl.mp hy)

end LinearArboricity
