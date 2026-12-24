import LinearArboricity.Majorant
import LinearArboricity.CountWitness

/-! Initial potential. We partition the finite set of witnesses according
to the number of edges and use a geometric sum on the resulting interval. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Potential

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {U : Finset V}
    {x : V} {D : ℝ} {w : V → V → ℝ} {m s k g : ℕ}

open Real

variable {d L σ : ℝ}

noncomputable def family (G : SimpleGraph V) (x : V) (s g : ℕ) (E : Finset (Sym2 V)) :=
  (through G x s g).filter fun r => r.2 ⊆ E

noncomputable def phi (G : SimpleGraph V) (x : V) (s g : ℕ) (E : Finset (Sym2 V))
    (σ : ℝ) := ∑ r ∈ family G x s g E, σ^r.2.card

theorem initial (hd : 0 < d) (hl : 4 ≤ L)
    (hdeg : ∀ y, (G.degree y : ℝ) ≤ d) (ht : Thin G x g d L)
    (hs : 1 ≤ s) (hscale : 4 * ((s : ℝ) + 1)^3 * exp 3 ≤ exp (2 / 3 * log L))
    (hσ : 0 ≤ σ) (h : σ ≤ 2 * L^3 / d) (E : Finset (Sym2 V)) :
    phi G x s g E σ ≤ initialBound s L := by
  apply le_trans (b := ∑ r ∈ through G x s g, σ ^ r.2.card)
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
  have he (r) (hr : r ∈ through G x s g) : r.2.card ∈ Icc s (s*g) :=
    mem_Icc.mpr (through_sizes hr)
  have hsum := sum_fiberwise_of_maps_to' (s := through G x s g) (t := Icc s (s*g))
    (g := fun r : Record V => r.2.card) he (fun m : ℕ => σ^m)
  rw [← hsum]
  apply le_trans (b := ∑ m ∈ Icc s (s*g), (1/2 : ℝ)^m * initialBound s L)
  · apply sum_le_sum
    intro m hm
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (count_witness hd.le hl hdeg ht s m)
      (pow_nonneg hσ m)).trans (majorant (mem_Icc.mp hm).1 (by linarith : 1 ≤ L)
        hscale hσ hd h)
  · rw [← sum_mul]
    exact mul_le_of_le_one_left (exp_pos _).le (sparse_mass hs _)

end LinearArboricity.Potential
