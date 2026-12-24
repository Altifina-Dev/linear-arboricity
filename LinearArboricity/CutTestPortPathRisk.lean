import LinearArboricity.CutTestPortPaths

/-!
Numerical estimates for (T5) and (T6). The exit tests allow a larger
number of families at a given mark than do the window tests.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open LinearArboricity.Scale Body Cut.Draw Sampling LocalLemma Ranks

variable {V : Type*} [Fintype V] {M : SimpleGraph V} {A : Finset (Sym2 V)}
    {p a q : ℝ} {d k : ℕ}

noncomputable def pairCost (p a : ℝ) := 4 * exp (-(p^4*a/4))

noncomputable def pairTest (A : Finset (Sym2 V)) (p a : ℝ) : Cut.Draw.Task V where
  good f := |number A f - A.card*p^2| ≤ p^2*a/2
  scope := pathEnds A
  risk := pairCost p a

lemma pair_checked (ha : A ⊆ M.edgeFinset) (hm : ∀ x, M.degree x ≤ 1) (hp : 0 ≤ p)
    (hp' : p ≤ 1) (ha' : (A.card : ℝ) ≤ a) (hc : pairCost p a < 1) :
    (pairTest A p a).Checked p := by
  refine ⟨by change 0 ≤ pairCost p a; unfold pairCost; positivity,hc,?_,?_⟩
  · intro f g h
    simp only [Task.bad,pairTest,pair_reads A f g h]
  · have hh : (pairTest A p a).bad = fun f ↦
        if p^2*a/2 < |number A f - A.card*p^2| then 1 else 0 := by
      funext f
      simp only [Task.bad,pairTest,← not_le,ite_not]
    rw [hh]
    change _ ≤ pairCost p a / 2
    rw [pairCost]
    linarith only [pair_tail ha hm hp hp' ha']

namespace StageSize

variable (s : StageSize d k q)
include s

lemma window_cost : pairCost (tau d) k ≤ togetherCost d := by
  have hp : 0 < L3 d := by linarith only [s.three]
  have ho : 1 ≤ L3 d := by linarith only [s.three]
  have hh : 4 * L3 d ^ 41 ≤ (k : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right
      ((by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ (by norm_num) s.three 2))
      (by positivity)) ?_
    rw [← pow_add]
    exact (pow_le_pow_right₀ ho (by decide : 2 + 41 ≤ 5000)).trans
      (s.large.sizes.three_le.trans (Payment.minimum_four s.large s.many))
  refine mul_le_mul (by norm_num) (Real.exp_le_exp.mpr (neg_le_neg ?_))
    (Real.exp_pos _).le (by norm_num)
  unfold tau
  field_simp
  linarith only [hh]

lemma exit_cost (ha : (d:ℝ)/L2 d^230 ≤ a) :
    pairCost (tau d) a ≤ exp (-(√(d:ℝ))) * togetherCost d := by
  have hp : 0 < L3 d := by linarith only [s.three]
  have ho : 1 ≤ L3 d := by linarith only [s.three]
  have hl := s.large.regular.pos
  have hd := s.large.regular.dpos
  have h₀ : L3 d ^ 36 ≤ √(d:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact (pow_le_pow_right₀ ho (by decide : 36 * 2 ≤ 5000)).trans
      (s.large.sizes.three_le.trans ((le_self_pow₀ s.large.one (by decide : 5000 ≠ 0)).trans
        s.large.sizes.four_le))
  have h₁ : 8 * L3 d ^ 32 * L2 d ^ 230 ≤ √(d:ℝ) := by
    have hh := (pow_le_pow_right₀ s.large.regular.one
      (by decide : 230 ≤ 5000)).trans s.large.sizes.two_le
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right
       ((by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) s.three _))
       (by positivity)) hh (by positivity) (by positivity)) ?_
    rw [← pow_add,← pow_succ]
    exact h₀
  have h₂ : L3 d ^ 9 ≤ √(d:ℝ) := (pow_le_pow_right₀ ho (by decide : 9 ≤ 36)).trans h₀
  rw [pairCost,togetherCost,mul_left_comm _ (6:ℝ),← Real.exp_add]
  refine mul_le_mul (by norm_num) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by norm_num)
  have he : 2 * √(d:ℝ) ≤ tau d^4 * a/4 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ tau d ^ 4)) (by norm_num))
    have ht := mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg (d:ℝ))
    rw [← sq,Real.sq_sqrt hd.le] at ht
    unfold tau
    field_simp
    linarith only [ht]
  linarith only [he,h₂]

end StageSize
end LinearArboricity.Cycles.StageRanks
