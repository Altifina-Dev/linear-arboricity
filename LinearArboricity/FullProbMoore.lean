import LinearArboricity.WaitingDirections

/-! The simple graph case of the Moore bound. Use the disjoint
sets of forward destinations for every neighbor other than the parent. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.FullProb

open Terminal.Directions

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r s : ℕ}

lemma branch {x y : V} (hg : Girth G (2*s)) (hd : ∀ v, r+1 ≤ G.degree v)
    {n : ℕ} (hn : n ≤ s) (ha : G.Adj y x) :
    r^n ≤ (labels G univ n x y).card := by
  induction n generalizing x y with
  | zero =>
    rw [pow_zero]
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,.nil,le_rfl,by simp [ha.ne.symm]⟩⟩
  | succ n ih =>
    let T := (G.neighborFinset y).erase x
    have hc : r ≤ T.card := by
      unfold T
      rw [card_erase_of_mem ((mem_neighborFinset _ _ _).mpr ha),card_neighborFinset_eq_degree]
      have := hd y
      omega
    have adj (z) (hz : z ∈ T) := (mem_neighborFinset G y z).mp (mem_erase.mp hz).2
    have hs : T.biUnion (labels G univ n y) ⊆ labels G univ (n+1) x y := by
      refine biUnion_subset.mpr fun z hz => ?_
      exact hg.forward (by omega) ha (adj z hz) (mem_erase.mp hz).1.symm
    refine le_trans ?_ (card_le_card hs)
    rw [card_biUnion (fun a ha b hb hn' =>
      hg.disjoint (by omega) (adj a ha) (adj b hb) hn')]
    calc
      _ = r * r^n := pow_succ' _ _
      _ ≤ T.card * r^n := Nat.mul_le_mul_right _ hc
      _ = ∑ _z ∈ T, r^n := by simp
      _ ≤ _ := sum_le_sum fun z hz => ih (by omega) (adj z hz).symm

lemma moore [Nonempty V] (hr : 0 < r) (hs : 0 < s) (hg : Girth G (2*s))
    (hd : ∀ v, r+1 ≤ G.degree v) : r^s < Fintype.card V := by
  obtain _|n := s
  · omega
  obtain ⟨x⟩ := ‹Nonempty V›
  let T := G.neighborFinset x
  have adj (v) (hv : v ∈ T) := (mem_neighborFinset G x v).mp hv
  have ht : r < T.card := hd x
  have hh : (T.biUnion (labels G univ n x)).card ≤ Fintype.card V := card_le_univ _
  rw [card_biUnion (fun a ha b hb hn' =>
    hg.disjoint (by omega) (adj a ha) (adj b hb) hn')] at hh
  refine lt_of_lt_of_le ?_ hh
  calc
    _ = r * r^n := pow_succ' _ _
    _ < T.card * r^n := Nat.mul_lt_mul_of_pos_right ht (pow_pos hr _)
    _ = ∑ _v ∈ T, r^n := by simp
    _ ≤ _ := sum_le_sum fun v hv => branch hg hd (by omega) (adj v hv).symm

end LinearArboricity.FullProb
