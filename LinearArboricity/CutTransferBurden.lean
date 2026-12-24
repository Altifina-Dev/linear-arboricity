import LinearArboricity.CutTransferVisits
import LinearArboricity.CutTransferAggregate

/-! Marginal occupancy summed over the pairs of endpoints. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U I : Type*} [Fintype I] {W : U → U → ℝ} {S T : Finset U}
    {A B : List (Finset U)} {ζ b : ℝ} {n : ℕ} {D : Finset (Finset U)} {x y : I → U}

theorem Mixing.sqrt (h : Mixing ζ) : 1/√ζ ≤ 1/3 :=
  one_div_le_one_div_of_le (by norm_num) ((Real.le_sqrt (by norm_num) h.pos.le).mpr
    (by linarith only [h.base]))

theorem Layers.link_pos (d : Layers W ζ n D) (h : Mixing ζ) (hn : (n : ℝ) ≤ exp ζ)
    (hA : ∀ S ∈ A, S ∈ D) (hl : ⌈ζ^3⌉₊ ≤ A.length+1)
    (hu : A.length ≤ ⌈ζ^3⌉₊) (x y : U) : 0 < links W A x y :=
  lt_of_lt_of_le (div_pos (by linarith only [h.sqrt] : 0 < 1-1/√ζ) (Nat.cast_pos.mpr d.size))
    (d.long_paths h hn hA (by omega) hu x y).1

private theorem quotient_bound {x y z : ℝ} (h : Mixing ζ) (hn : 0 < n)
    (hx : 0 ≤ x) (hz : 0 < z) (hl : (1-1/√ζ) / n ≤ z) (hu : y ≤ (1+1/√ζ) / n) :
    x*y/z ≤ 2*x := by
  have he : y ≤ 2*z := by
    refine hu.trans ?_
    have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hp]
    linarith only [h.sqrt, (div_le_iff₀ hp).mp hl]
  rw [div_le_iff₀ hz]
  linarith only [mul_le_mul_of_nonneg_left he hx]

theorem Layers.visit_sum (d : Layers W ζ n D) (h : Mixing ζ) (hn : (n : ℝ) ≤ exp ζ)
    (hb : 0 ≤ b) (hx : ∀ z, ∑ i, W (x i) z ≤ b) (hy : ∀ z, ∑ i, W z (y i) ≤ b)
    (hA : ∀ S ∈ A, S ∈ D) (hl : ⌈ζ^3⌉₊ ≤ A.length+1)
    (hu : A.length ≤ ⌈ζ^3⌉₊) (hd : A.Pairwise Disjoint) (z : U) :
    ∑ i, visits W A (x i) (y i) z / links W A (x i) (y i) ≤ 4*b := by
  by_cases hv : ∃ T ∈ A, z ∈ T
  swap
  · have hh (T) (ht : T ∈ A) : z ∉ T := fun hz ↦ hv ⟨_, ht, hz⟩
    simp only [visits_zero W _ _ hh, zero_div, sum_const_zero]
    positivity
  obtain ⟨T, ht, hz⟩ := hv
  obtain ⟨A, B, rfl⟩ := List.append_of_mem ht
  obtain ⟨_, ha', hp⟩ := List.pairwise_append.mp hd
  have h₁ (S) (hs : S ∈ A) : z ∉ S :=
    fun hu ↦ disjoint_left.mp (hp S hs T (by simp)) hu hz
  have h₂ (S) (hs : S ∈ B) : z ∉ S :=
    fun hu ↦ disjoint_left.mp ((List.pairwise_cons.mp ha').1 S hs) hz hu
  have hL (S) (hs : S ∈ A) := hA S (by simp [hs])
  have hR (S) (hs : S ∈ B) := hA S (by simp [hs])
  have hpos := d.link_pos h hn hA hl hu
  have hlow i := (d.long_paths h hn hA (by omega) hu (x i) (y i)).1
  simp only [List.length_append, List.length_cons] at hl hu
  simp_rw [visits_split W _ _ hz h₁ h₂]
  rcases le_total A.length B.length with hlen | hlen
  · have hh (i : I) := quotient_bound h d.size (links_nonneg d.nonneg A (x i) z)
      (hpos _ _) (hlow i) (d.long_paths h hn hR (by omega) (by omega) z (y i)).2
    refine le_trans (sum_le_sum (fun i _ ↦ hh i)) ?_
    rw [← mul_sum]
    linarith only [d.aggregate h hb hx hL (by omega) z]
  · have hh (i : I) := quotient_bound h d.size (links_nonneg d.nonneg B z (y i))
      (hpos _ _) (hlow i) (d.long_paths h hn hL (by omega) (by omega) (x i) z).2
    simp_rw [mul_comm (links W A _ z) (links W B z _)]
    refine le_trans (sum_le_sum (fun i _ ↦ hh i)) ?_
    rw [← mul_sum]
    have he := d.swap.aggregate h hb (x := y) hy (A := B.reverse)
      (fun S hS ↦ hR S (List.mem_reverse.mp hS)) (by rw [List.length_reverse]; omega) z
    simp only [links_reverse] at he
    linarith only [he]

end LinearArboricity.Cut
