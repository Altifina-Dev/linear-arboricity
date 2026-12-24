import LinearArboricity.WaitingScoreOutcome

/-! Numerical choices for simultaneous retention of trial vertices
and permission of defects at expander hubs. -/

open Real Finset
open scoped Classical

namespace LinearArboricity.Terminal.Scores
open Fragments TagTest Project Links Scale

universe u

variable {V J B A : Type u} [Fintype B] [Fintype J] [Fintype A]
    {T : Finset V} {s : A → ↥T → ℝ} {S : A → Finset ↥T} {K d : ℕ}

noncomputable def activation (d : ℕ) := 1/L2 d^100

lemma activation_bound (h : Transfer.Large K d) :
    0 < activation d ∧ activation d ≤ 1/2 ∧ 1/unit d ≤ activation d := by
  have hh : 1 ≤ L2 d := by linarith only [big h]
  have hu : 2 ≤ L2 d ^ 100 := by
    refine le_trans (b := L2 d) (by linarith only [big h]) ?_
    simpa using pow_le_pow_right₀ hh (by decide : 1 ≤ 100)
  exact ⟨one_div_pos.mpr (by linarith only [hu] : 0 < L2 d ^ 100),
    one_div_le_one_div_of_le (by norm_num) hu,
    one_div_le_one_div_of_le (by linarith only [hu]) (degree_bound h (by decide))⟩

lemma activation_cost (h : Transfer.Large K d) :
    2*exp (unit d)*exp (-(unit d^20)/4) + 2*2*exp (-(unit d^20)/4) ≤ allowance d := by
  have he := (expense h).total
  have hh : 1 ≤ (d:ℝ) ^ K := one_le_pow₀ h.one
  have hn : exp (unit d) ≤ exp (unit d^2) := Real.exp_le_exp.mpr
    (by simpa using pow_le_pow_right₀ (unit_one h) (by decide : 1 ≤ 2))
  have hz : 1 ≤ exp (unit d^2) := Real.one_le_exp_iff.mpr (sq_nonneg _)
  have hc : 2*exp (unit d) + 2*2 ≤ 8*((d:ℝ)^K * exp (unit d^2)) := by
    linarith only [hn,hz,le_mul_of_one_le_left (exp_pos (unit d^2)).le hh]
  linarith only [he,mul_le_mul_of_nonneg_right hc (exp_pos (-(unit d^20)/4)).le]

lemma activation_error (h : Transfer.Large K d) : unit d ^ 90 ≤ d / L2 d^100 := by
  have hp : 0 < L2 d := by linarith only [big h]
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (degree_bound h (by decide)) (by
    exact pow_nonneg (unit_pos h).le _)) ?_
  rw [← pow_succ]
  exact (pow_le_pow_right₀ (unit_one h) (by decide : 91 ≤ 100)).trans_eq (unit_eq _)

lemma score_lower (h : Transfer.Large K d) (a : ℝ)
    (ha : d/L2 d^126 ≤ a) : unit d ^ 90 ≤ activation d/2*a := by
  have hp := unit_pos h
  have hl : 0 < L2 d := by linarith only [big h]
  have hu : unit d ^ 99 ≤ a := by
    refine le_trans ?_ ha
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (degree_bound h (by decide)) (by positivity)).trans_eq
      (by rw [← pow_succ,unit_eq])
  have he : unit d ^ 90 ≤ 1/unit d/2*unit d ^ 99 := by
    field_simp
    linarith only [unit_gap h 0 8 (by decide),pow_zero (unit d)]
  exact he.trans (mul_le_mul (div_le_div_of_nonneg_right (activation_bound h).2.2 (by norm_num))
    hu (by positivity) (div_nonneg (activation_bound h).1.le (by norm_num)))

noncomputable def retain (h : Transfer.Large K d) (hk : Fintype.card B ≤ d)
    (hs : ∀ i, ∀ e ∈ S i, |s i e| ≤ 2)
    (hu : ∀ i, d/L2 d^126 ≤ ∑ e ∈ S i, s i e)
    (hr : ∀ i, ((S i).card:ℝ) ≤ unit d ^ 102)
    (hc : ∀ e, Project.column S e ≤ exp (unit d)) :
    Margins T s S (Prod.fst : J × B → J) (activation d) (unit d ^ 90) := by
  have hp := unit_pos h
  have ht := unit_big h
  have hh : (2*2:ℝ)^2 ≤ unit d ^ 3 := by
    have hu := pow_le_pow_right₀ (unit_one h) (by decide : 1 ≤ 3)
    rw [pow_one] at hu
    linarith only [hu,ht]
  have row := small h (by positivity) (le_refl (unit d ^ 102)) hh (le_refl _)
  refine ⟨unit d^102,exp (unit d),unit d^20,1/unit d^20,allowance d,hs,
    fun i => score_lower h _ (hu i),(activation_bound h).1.le,(activation_bound h).2.1,
    row.nonneg,by unfold allowance; positivity,hr,?_,hc,?_,row.width,activation_cost h⟩
  · intro j
    rw [family_size,sheet_count]
    have hu : (Fintype.card B:ℝ) ≤ d := Nat.cast_le.mpr hk
    rw [← unit_eq d] at hu
    linarith only [hu,unit_gap h 100 102 (by decide),pow_nonneg hp.le 100]
  · simpa only [mul_comm (unit d ^ 102)] using row.tail

end LinearArboricity.Terminal.Scores
