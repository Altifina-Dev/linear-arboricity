import LinearArboricity.Finalize

/-! Counting incidences for the four rows in §12, before and after the
removal of edges with a blocked end. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles

open Kind

universe u

variable {V : Type u} [Fintype V] {n d q : ℕ} {G H : SimpleGraph V} {Z : Finset V}
    {F : Fin q → SimpleGraph V} {r : Fin q} {C L : Fin n → SimpleGraph V}
    {k : Fin n → Kind} {τ d' : ℝ}

theorem count_le (hs : Pairwise fun i j => Disjoint (L i).edgeSet (L j).edgeSet)
    (I : Finset (Fin n)) (sub : ∀ i ∈ I, L i ≤ H) (x : V) :
    (∑ i ∈ I, ((L i).degree x : ℝ)) ≤ (H.degree x : ℝ) := by
  have hd : I.toSet.PairwiseDisjoint (fun i => (L i).neighborFinset x) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro y hi hj
    rw [mem_neighborFinset] at hi hj
    exact Set.disjoint_left.mp (hs hij) (show s(x,y) ∈ (L i).edgeSet from hi) hj
  have hc : I.biUnion (fun i => (L i).neighborFinset x) ⊆ H.neighborFinset x := by
    intro y hy
    obtain ⟨i, hi, he⟩ := mem_biUnion.mp hy
    rw [mem_neighborFinset] at he ⊢
    exact sub i hi he
  have h := card_le_card hc
  rw [card_biUnion hd] at h
  simp only [card_neighborFinset_eq_degree] at h
  exact_mod_cast h

/-- The selected windows are charged at most twice at a vertex. The costs
of the stages have sum at most half the degree. -/
structure StageCounts (L : Fin n → SimpleGraph V) (k : Fin n → Kind)
    (d : ℕ) (τ : ℝ) (s : ℕ) (cost : Fin s → ℕ) (phase : Fin n → Fin s) : Prop where
  total : ∑ i, 2 * cost i ≤ d
  ports : ∀ i x, ∑ j ∈ (family k large).filter (fun j => phase j = i),
    ((L j).degree x : ℝ) ≤ (1 + 2 / log d) * τ * (2 * cost i)
  windows : ∀ i x, (((family k small).filter
    (fun j => phase j = i ∧ x ∈ (L j).support)).card : ℝ) ≤ 4 * τ ^ 2 * cost i

variable {s : ℕ} {cost : Fin s → ℕ} {phase : Fin n → Fin s}

theorem count_stages (Z : Finset V) (charge : ℝ) (hz : 0 ≤ charge)
    (ht : ∑ i, 2 * cost i ≤ d) (I : Finset (Fin n)) (x : V)
    (hi : ∀ i, ∑ j ∈ I.filter (fun j => phase j = i),
      ((L j).degree x : ℝ) ≤ charge * (2 * cost i)) :
    ∑ j ∈ I, ((clean L Z j).degree x : ℝ) ≤ charge * d := by
  calc
    _ ≤ ∑ j ∈ I, ((L j).degree x : ℝ) := sum_le_sum fun j _ =>
      Nat.cast_le.mpr (degree_le_of_le (clean_le _ _ _))
    _ = ∑ i, ∑ j ∈ I.filter (fun j => phase j = i), ((L j).degree x : ℝ) := by
      simp only [sum_filter]
      rw [sum_comm]
      simp
    _ ≤ ∑ i, charge * (2 * cost i) := sum_le_sum fun i _ => hi i
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hz

theorem StageCounts.small_count (h : StageCounts L k d τ s cost phase)
    (ht : ∀ i x, (L i).degree x ≤ 2) (Z : Finset V) (x : V) :
    ∑ j ∈ family k small, ((clean L Z j).degree x : ℝ) ≤ 4 * τ ^ 2 * d := by
  refine count_stages (phase := phase) Z _ (by positivity) h.total _ x ?_
  intro i
  let I := (family k small).filter fun j => phase j = i
  have he : I.filter (fun j => x ∈ (L j).support) =
      (family k small).filter (fun j => phase j = i ∧ x ∈ (L j).support) := by
    exact filter_filter _ _ _
  have hw := h.windows i x
  rw [← he] at hw
  have hh : ∑ j ∈ I, ((L j).degree x : ℝ) ≤
      ∑ j ∈ I.filter (fun j => x ∈ (L j).support), (2 : ℝ) := by
    conv_rhs => rw [sum_filter]
    refine sum_le_sum fun j _ => ?_
    split
    · exact_mod_cast ht j x
    · next hn =>
      have he : (L j).neighborFinset x = ∅ := by
        ext y
        simp only [mem_neighborFinset, notMem_empty, iff_false]
        exact fun e => hn ⟨y,e⟩
      simp [← card_neighborFinset_eq_degree, he]
  rw [sum_const, nsmul_eq_mul] at hh
  linarith only [hh, hw]

end LinearArboricity.Cycles
