import LinearArboricity.WaitingSideSmall

/-! Side differences of each large expander. Here the scheduled
tests bound the discrepancy on the full bundle without a hub. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Signs Splitting Links Scale

universe u

variable {V J W : Type u} [Fintype W] [Fintype J] [Fintype V]
    {I : Type*} {tags : J → W → V → Finset I}
    {f z : I → Bool} {k d : ℕ} {j : J} {a : ℝ}

noncomputable def signed (f : I → Bool) (e : I) := (value (f e):ℝ)

lemma branch_eq (S : Finset I) (f z : I → Bool) (c : Bool) :
    (branch S f z c : ℝ) = ∑ e ∈ S.filter (fun e => z e = c), signed f e := by
  rw [branch,diff,Int.cast_sum]
  rfl

lemma abs_bound (S : Finset I) (f z : I → Bool)
    (h : |Scores.error S (signed f) z| ≤ a) (c : Bool) :
    (|branch S f z c|:ℝ) ≤ |(diff S f:ℝ)|/2 + a := by
  rw [branch_eq,diff,Int.cast_sum]
  rw [← Scores.error_child _ _ _ c] at h
  have hh := abs_add_le ((∑ e ∈ S, signed f e)/2)
    ((∑ e ∈ S.filter (fun e => z e = c), signed f e) - (∑ e ∈ S, signed f e)/2)
  rw [add_sub_cancel,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  exact hh.trans (add_le_add le_rfl h)

omit [Fintype J] in
lemma large_sum (h : ∀ i, |Scores.error (bundle tags j i) (signed f) z| ≤ a)
    (hk : Fintype.card W * (2:ℝ) = k) :
    (∑ i, ∑ c, (|branch (bundle tags j i) f z c|:ℝ)) ≤
      (∑ i, |(diff (bundle tags j i) f:ℝ)|) + k*a := by
  have hh (i : W) : (∑ c, (|branch (bundle tags j i) f z c|:ℝ)) ≤
      |(diff (bundle tags j i) f:ℝ)| + 2*a := by
    rw [Fintype.sum_bool]
    linarith only [abs_bound _ _ _ (h i) true,abs_bound _ _ _ (h i) false]
  have hu := sum_le_sum (s := univ) (fun i _ => hh i)
  rwa [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_assoc,hk] at hu

end LinearArboricity.Terminal.Project
