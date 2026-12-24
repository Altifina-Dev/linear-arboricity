import LinearArboricity.WaitingBranch

/-! Blocked neighbors through a branch. The denominator may be either
the cost of the group or the current degree in its kernel. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Waiting

/-- Count splits and transfers separately. At a transfer one incident
edge may disappear and at most four neighbors can become blocked. -/
inductive Exposure (L A : ℝ) (k x : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | start : Exposure L A k x 0 0 k x
  | transfer {s t l y m z : ℕ} (h : Exposure L A k x s t l y)
      (loss : l ≤ m + 1) (gain : z ≤ y + 4)
      (low : 6 * L ^ 3 ≤ m) (high : z ≤ 2*m) :
      Exposure L A k x s (t+1) m z
  | split {s t l y m z : ℕ} (h : Exposure L A k x s t l y)
      (a : ℝ) (ha : 0 ≤ a) (hl : (l : ℝ) ≤ 8*m)
      (low : a*l ≤ m + A/L^2*l) (up : (z : ℝ) ≤ a*y + A/L^2*l)
      (high : z ≤ 2*m) : Exposure L A k x (s+1) t m z

variable {L A C D : ℝ} {k x s t l y : ℕ}

noncomputable def increase (L A : ℝ) (s t : ℕ) : ℝ :=
  s * (24*A/L^2) + t * (1/L^3)

lemma Exposure.bound (h : Exposure L A k x s t l y) (hp : 0 < L)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hx : (x : ℝ) ≤ C*k) :
    (y : ℝ) ≤ (C + increase L A s t) * l := by
  induction h with
  | start => simpa [increase] using hx
  | @transfer s t l y m z h loss gain low high ih =>
    let b := C + increase L A s t
    have hb : 0 ≤ b := by unfold b increase; positivity
    have he : C + increase L A s (t + 1) = b + 1/L^3 := by
      unfold b increase
      push_cast
      ring
    rw [he]
    by_cases h2 : 2 ≤ b
    · exact (show (z : ℝ) ≤ 2*m by exact_mod_cast high).trans
        (mul_le_mul_of_nonneg_right (h2.trans (le_add_of_nonneg_right (by positivity)))
          (Nat.cast_nonneg _))
    have hg : (z : ℝ) ≤ y + 4 := by exact_mod_cast gain
    have hl : (l : ℝ) ≤ m + 1 := by exact_mod_cast loss
    have hu : 6 ≤ 1/L^3 * m := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact low
    change (y : ℝ) ≤ b * l at ih
    linarith only [hu, hg, ih, mul_le_mul_of_nonneg_left hl hb, h2]
  | @split s t l y m z h a hpos hl low up high ih =>
    let b := C + increase L A s t
    have hb : 0 ≤ b := by unfold b increase; positivity
    have he : C + increase L A (s + 1) t = b + 24*A/L^2 := by
      unfold b increase
      push_cast
      ring
    rw [he]
    by_cases h2 : 2 ≤ b
    · exact (show (z : ℝ) ≤ 2*m by exact_mod_cast high).trans
        (mul_le_mul_of_nonneg_right (h2.trans (le_add_of_nonneg_right (by positivity)))
          (Nat.cast_nonneg _))
    change (y : ℝ) ≤ b * l at ih
    have h1 := mul_le_mul_of_nonneg_left ih hpos
    have h3 := mul_le_mul_of_nonneg_left low hb
    have h4 := mul_le_mul_of_nonneg_right (not_le.mp h2).le
      (by positivity : 0 ≤ A/L^2 * l)
    have h5 := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ A/L^2)
    simp only [div_eq_mul_inv] at h3 h4 h5 up ⊢
    linarith only [up, h1, h3, h4, h5]

lemma Exposure.total (h : Exposure L A k x s t l y) (hp : 0 < L)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hx : (x : ℝ) ≤ C/L*k)
    (hs : (s : ℝ) ≤ D*L) (ht : (t : ℝ) ≤ D*L^2) :
    (y : ℝ) ≤ (C + 24*A*D + D)/L * l := by
  refine (h.bound hp ha (div_nonneg hc hp.le) hx).trans
    (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have h1 := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 24*A/L^2)
  have h2 := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 1/L^3)
  refine (add_le_add_left (add_le_add h1 h2) (C/L)).trans ?_
  exact le_of_eq (by field_simp; ring)

end LinearArboricity.Waiting
