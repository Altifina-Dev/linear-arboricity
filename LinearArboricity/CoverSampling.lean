import LinearArboricity.Sampling

/-! A two-sided sampling bound for the matching and attachment constructions
in §8.1. The error is a small fraction of the expectation plus O(log² d). -/

open Finset Real Filter
open scoped Classical

namespace LinearArboricity.Cover

open Sampling LocalLemma

variable {d : ℕ} {p : ℝ} {I J : Type*} [Fintype I] [Fintype J]

structure Large (d : ℕ) : Prop where
  degree : 32 ≤ d
  log_bound : 1000 ≤ log d
  size : (log d) ^ 6 ≤ (d : ℝ)

lemma eventually_large : ∃ D : ℕ, ∀ d ≥ D, Large d := by
  have ha := (isLittleO_log_rpow_rpow_atTop 6 (by norm_num : (0 : ℝ) < 1)).def
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨A, hA⟩ := eventually_atTop.1 ha
  obtain ⟨B, hB⟩ := exists_nat_gt (max A (exp 1000))
  refine ⟨max B 32, fun d hd => ?_⟩
  obtain ⟨hb, hc⟩ := max_le_iff.mp hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨ha', he'⟩ := max_lt_iff.mp (hB.trans_le (show (B : ℝ) ≤ d by exact_mod_cast hb))
  refine ⟨hc, ((Real.lt_log_iff_exp_lt hd').mpr he').le, ?_⟩
  have hg := hA _ ha'.le
  simp only [Real.norm_eq_abs, Real.rpow_ofNat, Real.rpow_one, one_mul] at hg
  exact (le_abs_self _).trans (hg.trans_eq (abs_of_nonneg hd'.le))

noncomputable def slack (d : ℕ) := 1 / (16 * log d)
noncomputable def error (d : ℕ) := 4096 * (log d) ^ 2

lemma Large.slack_le (hd : Large d) : 0 < slack d ∧ slack d ≤ 1 / 4 := by
  have hl := hd.log_bound
  have hp : 0 < log d := by linarith
  unfold slack
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

def good (p : ℝ) (d : ℕ) (upper : Bool) (n s : ℝ) : Prop :=
  if upper then s ≤ (1 + slack d) * p * n + error d
  else (1 - slack d) * p * n - error d ≤ s

def violation (p : ℝ) (d : ℕ) (upper : Bool) (n s : ℝ) : Prop := ¬ good p d upper n s

lemma probability (hd : Large d) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 4) (b : Bool) :
    mean (weight (fun _ : J => coin p))
      (fun z => if violation p d b (∑ j, w j) (draws w z) then 1 else 0) ≤
      1 / (d : ℝ) ^ 8 := by
  let t := slack d / 4
  have hs := hd.slack_le
  have ht : 0 < t := by unfold t; linarith [hs.1]
  have ht' : |t| ≤ 1 / 4 := by rw [abs_of_pos ht]; unfold t; linarith [hs.2]
  have hl := hd.log_bound
  have hpos : 0 < log d := by linarith
  have he : t * error d = 64 * log d := by
    unfold t slack error
    field_simp
    ring
  have hd' : (0 : ℝ) < d := by have := hd.degree; exact_mod_cast (show 0 < d by omega)
  have he' : exp (8 * log d) = (d : ℝ)^8 := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hd']
  have hu : exp (-(64 * log d)) ≤ 1 / (d : ℝ) ^ 8 := by
    rw [← he', one_div, ← exp_neg, exp_le_exp]
    linarith
  let n := ∑ j, w j
  refine le_trans ?_ hu
  cases b
  · have eq : -(64 * log d) = (p * (-t) + 4 * p * (-t) ^ 2) * n -
        (-t) * ((1 - slack d) * p * n - error d) := by
      rw [← he]
      unfold t
      ring
    rw [eq]
    refine tail w hw hp hp' (by rw [abs_neg]; exact ht') _ _ ?_
    intro z hz
    simp only [violation, good, Bool.false_eq_true, ↓reduceIte, not_le] at hz
    exact mul_le_mul_of_nonpos_left hz.le (neg_nonpos.mpr ht.le)
  · have eq : -(64 * log d) = (p * t + 4 * p * t ^ 2) * n -
        t * ((1 + slack d) * p * n + error d) := by
      rw [← he]
      unfold t
      ring
    rw [eq]
    refine tail w hw hp hp' ht' _ _ ?_
    intro z hz
    simp only [violation, good, ↓reduceIte, not_le] at hz
    exact mul_le_mul_of_nonneg_left hz.le ht.le

lemma sample (hd : Large d) (hp : 0 ≤ p) (hp' : p ≤ 1) (w : I → J → ℝ)
    (b : I → Bool) (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 4)
    (hr : ∀ i, (univ.filter fun j => w i j ≠ 0).card ≤ d ^ 3)
    (hc : ∀ j, (univ.filter fun i => w i j ≠ 0).card ≤ 8 * d ^ 3) :
    ∃ z : J → Bool, ∀ i, good p d (b i) (∑ j, w i j) (draws (w i) z) := by
  let row i := univ.filter fun j => w i j ≠ 0
  let col j := univ.filter fun i => w i j ≠ 0
  let N i := (row i).biUnion col
  let bad i := fun z => violation p d (b i) (∑ j, w i j) (draws (w i) z)
  have he : (32 : ℝ) ≤ d := by exact_mod_cast hd.degree
  have hd' : (0 : ℝ) < d := by linarith
  have hs : (32 : ℝ) ≤ (d : ℝ)^2 := by nlinarith
  have ha (i) : (N i).card * (2 / (d : ℝ)^8) ≤ 1 / 2 := by
    have hh : (N i).card ≤ d ^ 3 * (8 * d ^ 3) := by
      refine card_biUnion_le.trans ((sum_le_sum (s := row i) (fun j _ => hc j)).trans ?_)
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hr i)
    have hh' : ((N i).card : ℝ) ≤ (d : ℝ)^3 * (8 * (d : ℝ)^3) := by exact_mod_cast hh
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hh', mul_le_mul_of_nonneg_right hs (show (0 : ℝ) ≤ (d : ℝ)^6 by positivity)]
  have hb : (2 : ℝ) / (d : ℝ)^8 < 1 := by
    have hv := pow_le_pow_right₀ (by linarith : 1 ≤ (d : ℝ)) (by decide : 2 ≤ 8)
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have read (i) (x y : J → Bool) (eq : ∀ j ∈ row i, x j = y j) : bad i x ↔ bad i y := by
    have h : draws (w i) x = draws (w i) y := by
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : w i j = 0
      · simp [hj]
      · rw [eq j (mem_filter.mpr ⟨mem_univ _, hj⟩)]
    unfold bad
    rw [h]
  have off (i k) (_ : i ≠ k) (h : i ∉ N k) : Disjoint (row i) (row k) := by
    refine disjoint_left.mpr fun j hi hk => h (mem_biUnion.mpr ⟨j, hk, ?_⟩)
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  have hevent (i) : mean (weight (fun _ : J => coin p))
      (fun z => if bad i z then 1 else 0) ≤ 2 / (d : ℝ)^8 / 2 := by
    rw [show (2 : ℝ) / (d : ℝ)^8 / 2 = 1 / (d : ℝ)^8 by ring]
    exact probability hd hp hp' (w i) (hw i) (b i)
  obtain ⟨z, hz⟩ := avoid (fun _ : J => coin p) (fun _ => coin_pos hp hp')
    (fun _ => coin_sum _) bad row read N off _ (by positivity) hb ha hevent
  exact ⟨z, fun i => not_not.mp (hz i)⟩

end LinearArboricity.Cover
