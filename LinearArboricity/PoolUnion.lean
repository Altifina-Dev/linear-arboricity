import LinearArboricity.PoolDraw

/-! Union bounds over vertices and all nonempty subsets of one test set. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Pool

variable {I J α : Type*} [Fintype I] [Fintype J] {p : I → ℝ} {a b : ℝ} {n : ℕ}

noncomputable def tiny (n : ℕ) := exp (-(16 * log n))

lemma tiny_eq (hn : (0 : ℝ) < n) : tiny n = 1 / (n : ℝ)^16 := by
  rw [tiny, Real.exp_neg, show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num,
    Real.exp_nat_mul, Real.exp_log hn, one_div]

lemma tiny_pos (n : ℕ) : 0 < tiny n := exp_pos _

lemma tiny_sum (hn : (32 : ℝ) ≤ n) : 6 * (n : ℝ) ^ 2 * tiny n ≤ 1 / (n : ℝ)^8 := by
  have hp : (0 : ℝ) < n := by linarith
  have h5 : 6 ≤ (n : ℝ)^6 :=
    le_trans (show 6 ≤ (n : ℝ) by linarith) (by
      simpa using pow_le_pow_right₀ (show 1 ≤ (n : ℝ) by linarith) (show 1 ≤ 6 by decide))
  rw [tiny_eq hp, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h5 (show 0 ≤ (n : ℝ)^10 by positivity)]

lemma tiny_aux (hn : (32 : ℝ) ≤ n) : (n : ℝ) * tiny n ≤ 1 := by
  have hp : (0 : ℝ) < n := by linarith
  rw [tiny_eq hp, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
  simpa using pow_le_pow_right₀ (show 1 ≤ (n : ℝ) by linarith) (show 1 ≤ 16 by decide)

lemma sum_subsets (hn : (32 : ℝ) ≤ n) (S : Finset α) (hc : S.card ≤ n) :
    ∑ X ∈ S.powerset.erase ∅, tiny n ^ X.card ≤ 2 * (n : ℝ) * tiny n := by
  let t := tiny n
  have hp : 0 ≤ t := (tiny_pos _).le
  have h : (1 + t)^S.card = ∑ X ∈ S.powerset, t ^ X.card := by
    simpa using prod_one_add (f := fun _ => t) S
  rw [← add_sum_erase _ _ (mem_powerset.mpr (empty_subset S)), card_empty, pow_zero] at h
  have hs : (S.card : ℝ) * t ≤ n * t :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hp
  have h1 : |n * t| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact tiny_aux hn
  have he := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le h1)
  have he' : (1 + t)^S.card ≤ exp (n * t) := by
    rw [add_comm]
    refine le_trans (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _) ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    exact hs
  have hh : (n * t) ^ 2 ≤ n * t := by
    nlinarith only [show 0 ≤ n * t by positivity, show n * t ≤ 1 from tiny_aux hn]
  change ∑ X ∈ S.powerset.erase ∅, t ^ X.card ≤ 2 * (n : ℝ) * t
  linarith only [h, he, he', hh]

lemma Law.both (h : Law p) {A B : (J → I) → Prop}
    (ha : chance p (fun x => ¬ A x) ≤ a) (hb : chance p (fun x => ¬ B x) ≤ b) :
    chance p (fun x => ¬ (A x ∧ B x)) ≤ a + b := by
  refine le_trans ?_ (add_le_add ha hb)
  unfold chance LocalLemma.mean
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (h.nonneg x)
  by_cases ha' : A x <;> by_cases hb' : B x <;> simp [ha', hb']

lemma Law.all (h : Law p) {S : Finset α} (P : α → (J → I) → Prop)
    (hp : ∀ i ∈ S, chance p (fun x => ¬ P i x) ≤ a) :
    chance p (fun x => ¬ ∀ i ∈ S, P i x) ≤ S.card * a := by
  have hh := h.union (fun i x => ¬ P i x) (fun _ => a) hp
    (fun x => ¬ ∀ i ∈ S, P i x) (by intro x hx; push_neg at hx; exact hx)
  simpa [nsmul_eq_mul] using hh

lemma Law.subsets (h : Law p) (hn : (32 : ℝ) ≤ n) {S : Finset α} (hc : S.card ≤ n)
    (P : Finset α → (J → I) → Prop)
    (hp : ∀ X ⊆ S, X.Nonempty → chance p (fun x => ¬ P X x) ≤ tiny n ^ X.card) :
    chance p (fun x => ¬ ∀ X ⊆ S, X.Nonempty → P X x) ≤ 2 * (n : ℝ) * tiny n := by
  refine le_trans ?_ (sum_subsets hn S hc)
  apply h.union (fun X x => ¬ P X x)
  · intro X hX
    obtain ⟨hne, hs⟩ := mem_erase.mp hX
    exact hp X (mem_powerset.mp hs) (nonempty_iff_ne_empty.mpr hne)
  · intro x hx
    push_neg at hx
    obtain ⟨X, hs, hne, hX⟩ := hx
    exact ⟨X, mem_erase.mpr ⟨hne.ne_empty, mem_powerset.mpr hs⟩, hX⟩

end LinearArboricity.Pool
