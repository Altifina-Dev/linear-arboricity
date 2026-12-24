import LinearArboricity.CutTestDegrees

/-! Simultaneous control of all degrees and cut tests on one side of a layer. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U : Type*} [Fintype U] {E : U → U → Prop} {r t α ε : ℝ} {n : ℕ}

noncomputable def cost (E : U → U → Prop) (r t ε α : ℝ) (T : Finset U) : ℝ :=
  (if Tests (normArcs E t) r t (layerRange U t) (fun u ↦ gain α (bits T u)) then 0 else 1) +
  ∑ v, deviation (univ.filter fun u ↦ E u v) α ε t (bits T)

theorem cost_nonneg (E : U → U → Prop) (r t ε α : ℝ) (T : Finset U) :
    0 ≤ cost E r t ε α T :=
  add_nonneg (by split <;> norm_num) (sum_nonneg fun _ _ ↦ deviation_nonneg _ _ _ _ _)

def GoodLayer (E : U → U → Prop) (r t ε α : ℝ) (T : Finset U) :=
  Tests (normArcs E t) r t (layerRange U t) (fun u ↦ gain α (bits T u)) ∧
  Incoming E T (α * t) (2*ε)

theorem cost_good (hd : Incoming E univ t ε) (ha : 0 < α) {T : Finset U}
    (h : cost E r t ε α T < 1) : GoodLayer E r t ε α T := by
  unfold cost at h
  split at h
  · rename_i ht
    rw [zero_add] at h
    refine ⟨ht, fun v ↦ degree_ok ha (hd v) ?_⟩
    exact lt_of_le_of_lt (single_le_sum
      (f := fun v ↦ deviation (univ.filter fun u ↦ E u v) α ε t (bits T))
      (fun _ _ ↦ deviation_nonneg _ _ _ _ _) (mem_univ v)) h
  · exact False.elim (not_lt.mpr
      (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ deviation_nonneg _ _ _ _ _)) h)

theorem Incoming.cost_bound (hd : Incoming E univ t ε) (w : Bounds (normArcs E t) r t)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (ha : 0 < α) (ha' : α ≤ 1) (hl : 1/α ≤ r)
    (ht : 16*r ≤ α^2 * ε^2 * t) (hm : α * Fintype.card U = n) (hn : n ≤ Fintype.card U) :
    (∑ T ∈ powersetCard n univ, cost E r t ε α T) ≤
      (Fintype.card U).choose n * (2 * exp (-r)) := by
  have hc := w.fixed_size w.columns ha ha' zero_lt_one hl hm hn (layerRange U t)
  simp only [one_mul] at hc
  have hh (v : U) : ((univ.filter fun u ↦ E u v).card : ℝ) ≤ 2*t := by
    refine (hd v).2.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [he']) w.time.le
  unfold cost
  rw [sum_add_distrib, two_mul, mul_add]
  refine add_le_add hc ?_
  rw [sum_comm]
  refine le_trans (sum_le_sum (fun v _ ↦ deviation_fixed ha ha' he ht (hh v)
    w.large w.columns hm hn)) ?_
  rw [sum_const, nsmul_eq_mul, card_univ, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_right w.columns (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith only [w.large]

end LinearArboricity.Cut
