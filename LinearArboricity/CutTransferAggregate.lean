import LinearArboricity.CutTransferLong

/-! The sum of the forward masses from many endpoints stays small. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U I : Type*} [Fintype I] {W : U → U → ℝ} {S T : Finset U}
    {A B : List (Finset U)} {ζ b : ℝ} {n : ℕ} {D : Finset (Finset U)}

theorem Mixing.error (h : Mixing ζ) {k : ℕ} (hk : k ≤ ⌈ζ^3⌉₊) :
    1 + k * (5/2 * (1/ζ^4)) ≤ 5/4 := by
  cases k with
  | zero => norm_num
  | succ k =>
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [h.short hk, h.inv.2]

theorem Layers.aggregate_aux (d : Layers W ζ n D) (h : Mixing ζ) (hb : 0 ≤ b)
    {x : I → U} (hx : ∀ z, ∑ i, W (x i) z ≤ b)
    (hA : ∀ S ∈ A, S ∈ D) (hk : A.length ≤ ⌈ζ^3⌉₊) (z : U) :
    ∑ i, links W A (x i) z ≤ (1 + A.length * (5/2 * (1/ζ^4))) * b := by
  have hp := h.pos
  induction A using List.reverseRecOn generalizing z with
  | nil => simpa [links] using hx z
  | append_singleton A S ih =>
    have hS := hA S (by simp)
    rw [List.length_append, List.length_singleton] at hk ⊢
    have hh := ih (fun Z hZ ↦ hA Z (by simp [hZ])) (by omega)
    simp_rw [links_split W A [] S, links]
    rw [sum_comm]
    let c := 1 + A.length * (5/2 * (1/ζ^4))
    calc
      _ ≤ ∑ u ∈ S, c * b * W u z := by
        refine sum_le_sum fun u _ ↦ ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hh u) (d.nonneg _ _)
      _ ≤ c * b * (1 + 2*(1/ζ^4)) := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by unfold c; positivity)
        linarith only [(abs_le.mp (d.incoming S hS z)).2]
      _ ≤ _ := by
        have hc : c ≤ 5/4 := h.error (by omega)
        rw [Nat.cast_add, Nat.cast_one]
        unfold c at *
        linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ b*(1/ζ^4) by positivity)]

theorem Layers.aggregate (d : Layers W ζ n D) (h : Mixing ζ) (hb : 0 ≤ b)
    {x : I → U} (hx : ∀ z, ∑ i, W (x i) z ≤ b)
    (hA : ∀ S ∈ A, S ∈ D) (hk : A.length ≤ ⌈ζ^3⌉₊) (z : U) :
    ∑ i, links W A (x i) z ≤ 2*b :=
  (d.aggregate_aux h hb hx hA hk z).trans (mul_le_mul_of_nonneg_right
    ((h.error hk).trans (by norm_num)) hb)

end LinearArboricity.Cut
