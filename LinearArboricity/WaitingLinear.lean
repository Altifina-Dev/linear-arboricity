import LinearArboricity.WaitingStart
import LinearArboricity.CutTestFailure

/-! Linear tests of §9.1.3. Rows are vertices and columns are independent
signs. Signed multiplicities allow opposite contributions at the same vertex. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.TagTest
open Sampling LocalLemma

variable {V J : Type*} [Fintype V] [Fintype J] {m : V → J → ℕ} {c : V → J → ℝ}
    {k b : ℝ} {x y : J → Bool}

structure Data (m : V → J → ℕ) (c : V → J → ℝ) (k b : ℝ) : Prop where
  pos : 0 < k
  bound : 0 < b
  coeff : ∀ v j, |c v j| ≤ m v j
  rows : ∀ v, ∑ j, (m v j : ℝ) ≤ 2*k
  cols : ∀ j, ∑ v, (m v j : ℝ) ≤ b

noncomputable def sign (a : Bool) : ℝ := if a then 1 else -1

noncomputable def delta (c : V → J → ℝ) (x : J → Bool) (v : V) :=
  ∑ j, c v j * sign (x j)

noncomputable def inc (c : V → J → ℝ) (k : ℝ) (x : J → Bool) (v : V) :=
  delta c x v / (2*k)

noncomputable def influence (m : V → J → ℕ) (k : ℝ) (g : V → ℝ) (j : J) :=
  (∑ v, |g v| * (m v j : ℝ)) / k

omit [Fintype V] in
lemma delta_diff (v : V) {j : J} (h : ∀ i, i ≠ j → x i = y i) :
    delta c x v - delta c y v = c v j * (sign (x j) - sign (y j)) := by
  unfold delta
  rw [← sum_sub_distrib, sum_eq_single j]
  · ring
  · intro i _ hi
    rw [h _ hi, sub_self]
  · simp

lemma Data.diff (d : Data m c k b) (v : V) {j : J}
    (h : ∀ i, i ≠ j → x i = y i) :
    |delta c x v - delta c y v| ≤ 2 * m v j := by
  rw [delta_diff v h, abs_mul, mul_comm 2]
  have hs : |sign (x j) - sign (y j)| ≤ 2 := by
    unfold sign
    split <;> split <;> norm_num
  exact mul_le_mul (d.coeff v j) hs (abs_nonneg _) (Nat.cast_nonneg _)

lemma Data.change (d : Data m c k b) (g : V → ℝ) :
    Changes (fun x => ∑ v, g v * inc c k x v) univ (influence m k g) := by
  intro j _ x y h
  unfold influence
  rw [← sum_sub_distrib, Body.sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  rw [← mul_sub, abs_mul, inc, inc, ← sub_div, abs_div, abs_of_pos (mul_pos (by norm_num) d.pos),
    ← mul_div_assoc, div_le_div_iff₀ (mul_pos (by norm_num) d.pos) d.pos]
  linarith only [mul_le_mul_of_nonneg_left (d.diff v h)
    (mul_nonneg (abs_nonneg (g v)) d.pos.le)]

lemma Data.square (d : Data m c k b) (g : V → ℝ) (j : J) :
    (∑ v, |g v| * (m v j : ℝ))^2 ≤ b * ∑ v, (g v)^2 * (m v j : ℝ) := by
  let z := ∑ v, |g v| * (m v j : ℝ)
  have he (v : V) : 2*b*z*(|g v| * m v j) ≤
      b^2 * (g v ^ 2 * m v j) + z^2 * m v j := by
    have hh := mul_nonneg (sq_nonneg (b*|g v| - z)) (Nat.cast_nonneg (α := ℝ) (m v j))
    rw [sub_sq, mul_pow, sq_abs] at hh
    linarith only [hh]
  have ht := sum_le_sum (s := univ) (fun v _ => he v)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at ht
  change 2*b*z*z ≤ _ at ht
  change z^2 ≤ _
  apply le_of_mul_le_mul_left _ d.bound
  linarith only [ht, mul_le_mul_of_nonneg_left (d.cols j) (sq_nonneg z)]

lemma Data.variance (d : Data m c k b) (g : V → ℝ) :
    ∑ j, influence m k g j ^ 2 ≤ 2*b/k * ∑ v, g v ^ 2 := by
  have hp := d.pos
  have hb := d.bound
  unfold influence
  simp only [div_pow]
  rw [← Body.sum_div]
  have hh := sum_le_sum (s := univ) (fun j _ => d.square g j)
  rw [← mul_sum, sum_comm (f := fun j v => (g v)^2 * (m v j : ℝ))] at hh
  have hu : ∑ v, ∑ j, g v ^ 2 * (m v j : ℝ) ≤ ∑ v, g v ^ 2 * (2*k) := by
    refine sum_le_sum fun v _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (d.rows v) (sq_nonneg _)
  rw [← sum_mul] at hu
  refine (div_le_div_of_nonneg_right
    (hh.trans (mul_le_mul_of_nonneg_left hu hb.le)) (sq_nonneg k)).trans ?_
  exact le_of_eq (by field_simp)

theorem Data.linear (h : Data m c k b) (g : V → ℝ) :
    ∃ f : J → ℝ, Changes (fun x => ∑ v, g v * inc c k x v) univ f ∧
      ∑ j, f j ^ 2 ≤ 2*b/k * ∑ v, g v ^ 2 :=
  ⟨_, h.change g, h.variance g⟩

end LinearArboricity.TagTest
