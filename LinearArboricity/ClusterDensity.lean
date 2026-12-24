import LinearArboricity.ClusterBlock

/-! The density hypothesis for the compressed graph in Step 2 of v44 §2.4. -/

open scoped Classical
open Finset

namespace LinearArboricity.Cluster
universe u

variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {d : ℕ} {θ β ρ : ℝ}
  {W : Finset V} {S : Finset (Finset V × Finset V)}

/-- Charge each edge meeting Y \ W to a vertex there, allowing both incidences. -/
theorem degree_sum_bound (hsub : ∀ x ∈ W, ∀ y ∈ W, H.Adj x y → G.Adj x y)
    (Y : Finset V) :
    ∑ y ∈ Y, degIn H Y y ≤ (∑ y ∈ Y ∩ W, degIn G (Y ∩ W) y) +
      2 * ∑ y ∈ Y \ W, H.degree y := by
  have he (y : V) : degIn H Y y = degIn H (Y ∩ W) y + degIn H (Y \ W) y := by
    simp_rw [degIn_as_sum]
    exact (sum_inter_add_sum_diff Y W _).symm
  have hd (A : Finset V) (x : V) : degIn H A x ≤ H.degree x := by
    rw [← degIn_add_out H A x]
    exact Nat.le_add_right _ _
  have h1 : (∑ y ∈ Y ∩ W, degIn H (Y ∩ W) y) ≤ ∑ y ∈ Y ∩ W, degIn G (Y ∩ W) y := by
    refine sum_le_sum fun y hy => card_le_card fun z hz => ?_
    obtain ⟨hadj, hm⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨(G.mem_neighborFinset y z).mpr (hsub y (mem_inter.mp hy).2 z
      (mem_inter.mp hm).2 ((H.mem_neighborFinset y z).mp hadj)), hm⟩
  have h2 := sum_le_sum (s := Y \ W) (fun y _ => hd (Y ∩ W) y)
  have h3 := sum_le_sum (s := Y \ W) (fun y _ => hd Y y)
  rw [← sum_inter_add_sum_diff Y W (degIn H Y)]
  have he' : (∑ y ∈ Y ∩ W, degIn H Y y) =
      (∑ y ∈ Y ∩ W, degIn H (Y ∩ W) y) + ∑ y ∈ Y \ W, degIn H (Y ∩ W) y := by
    simp_rw [he, sum_add_distrib]
    rw [degree_sum_swap H (Y ∩ W) (Y \ W)]
  omega

/-- It suffices that the graph restricted to W only loses edges and that
the remaining vertices have degree at most d/5, as ensured by compression. -/
theorem Selection.compressed_sparse (hs : Selection G d θ β ρ S)
    (hρ : ρ ≤ 1 / 10)
    (hsub : ∀ x ∈ free S, ∀ y ∈ free S, H.Adj x y → G.Adj x y)
    (hdeg : ∀ y ∉ free S, H.degree y ≤ d / 5)
    (Y : Finset V) (hy : (Y.card : ℝ) ≤ (1 + θ) * d) :
    Sparse H d ρ Y := by
  have hs' := hs.sparse (Y ∩ free S) inter_subset_right
    ((Nat.cast_le.mpr (card_le_card inter_subset_left)).trans hy)
  rw [sparse_iff] at hs' ⊢
  have hb := degree_sum_bound hsub Y
  have hc : (∑ y ∈ Y \ free S, H.degree y) ≤ (Y \ free S).card * (d / 5) := by
    simpa using sum_le_sum (s := Y \ free S) (fun y hm => hdeg y (mem_sdiff.mp hm).2)
  have he : (((Y ∩ free S).card : ℝ) + (Y \ free S).card) = Y.card := by
    exact_mod_cast card_inter_add_card_sdiff Y (free S)
  have hl : 5 * (∑ y ∈ Y \ free S, H.degree y) ≤ (Y \ free S).card * d := by
    calc
      _ ≤ 5 * ((Y \ free S).card * (d / 5)) := Nat.mul_le_mul_left _ hc
      _ = (Y \ free S).card * (5 * (d / 5)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le d 5)
  have hr := mul_le_mul_of_nonneg_right hρ
    (show (0 : ℝ) ≤ d * ((Y \ free S).card : ℝ) by positivity)
  have hb' := Nat.cast_le (α := ℝ) |>.mpr hb
  have hl' := Nat.cast_le (α := ℝ) |>.mpr hl
  push_cast at hb' hl'
  rw [← he]
  linarith only [hs', hb', hl', hr,
    (show (0 : ℝ) ≤ d * ((Y \ free S).card : ℝ) by positivity)]

end LinearArboricity.Cluster
