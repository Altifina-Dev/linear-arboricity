import LinearArboricity.StageScale

/-! The deterministic pool sizes and the telescoping identity in §8.4. -/

open Finset
open scoped Classical

namespace LinearArboricity.Pool

open Stage

variable {m q k r : ℕ} {ks : List ℕ} {s : ℝ}

noncomputable def target (s : ℝ) (r : ℕ) : List ℕ → ℝ
  | [] => 0
  | [k] => 2 * s * k + 2 * r
  | k :: l :: _ => 2 * s * k + 2 * (1-s) * l

noncomputable def time (s : ℝ) (r : ℕ) (ks : List ℕ) (i : Fin ks.length) :=
  target s r (ks.drop i.val)

lemma suffix_sum (s : ℝ) (r k : ℕ) (ks : List ℕ) :
    ∑ i ∈ range (k :: ks).length, target s r ((k :: ks).drop i) =
      2 * ((ks.sum : ℝ) + r) + 2 * s * k := by
  induction ks generalizing k with
  | nil => simp [target, add_comm]
  | cons l ks ih =>
    rw [List.length_cons, sum_range_succ']
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [ih, target, List.sum_cons, Nat.cast_add]
    ring

lemma time_sum (h : Schedule m q ks r) (hs : s ≤ 1) :
    ∑ i, time s r ks i ≤ 2 * (q : ℝ) := by
  cases ks with
  | nil => simp
  | cons k ks =>
    unfold time
    rw [Fin.sum_univ_eq_sum_range (fun i => target s r ((k :: ks).drop i)), suffix_sum]
    have hh := congrArg (fun t : ℕ => (t : ℝ)) h.sum
    simp only [List.sum_cons, Nat.cast_add] at hh
    linarith only [hh, mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg k)]

lemma schedule_drop (h : Schedule m q ks r) (i : ℕ) :
    Schedule m ((ks.drop i).sum + r) (ks.drop i) r := by
  induction h generalizing i with
  | stop lo hi => simpa using Schedule.stop lo hi
  | step h tail ih =>
    cases i with
    | zero =>
      have hh := Schedule.step h tail
      rw [List.drop_zero, hh.sum]
      exact hh
    | succ i => simpa using ih i

lemma drop_nonempty (i : Fin ks.length) : ks.drop i.val ≠ [] := by
  have hh : (ks.drop i.val).length = ks.length - i.val := List.length_drop
  have := i.isLt
  intro he
  rw [he, List.length_nil] at hh
  omega

lemma target_bounds (h : Schedule m q ks r) (hne : ks ≠ []) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    2 * (m : ℝ) ≤ target s r ks ∧ q / (4 : ℝ) ≤ target s r ks ∧
      target s r ks ≤ 2 * q := by
  cases h with
  | stop => exact (hne rfl).elim
  | @step q k r ks hk tail =>
    have hq := hk.upper
    have hu := hk.lower
    have hm := hk.minimum
    have hd := hk.remains
    cases tail with
    | stop lo hi =>
      have he : (k : ℝ) + (q-k : ℕ) = q := by exact_mod_cast (show k + (q-k) = q by omega)
      have hr : (k : ℝ) ≤ (q-k : ℕ) := by exact_mod_cast (show k ≤ q-k by omega)
      have hk' : (m : ℝ) ≤ k := by exact_mod_cast hm
      rw [target]
      refine ⟨?_, ?_, ?_⟩ <;> linarith only [he, hr, hk', Nat.cast_nonneg (α := ℝ) k,
        mul_nonneg hs (Nat.cast_nonneg k), mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg k)]
    | @step _ l _ ls hl _ =>
      have h1 := hl.lower
      have h2 := hl.upper
      have h3 := hl.minimum
      have h4 : 2 * (m : ℝ) ≤ 2 * k := by exact_mod_cast (show 2*m ≤ 2*k by omega)
      have h5 : 2 * (m : ℝ) ≤ 2 * l := by exact_mod_cast (show 2*m ≤ 2*l by omega)
      have h6 : (q : ℝ) / 4 ≤ 2 * k := (div_le_iff₀ (by norm_num)).mpr
        (by exact_mod_cast (show q ≤ 2*k*4 by omega))
      have h7 : (q : ℝ) / 4 ≤ 2 * l := (div_le_iff₀ (by norm_num)).mpr
        (by exact_mod_cast (show q ≤ 2*l*4 by omega))
      have h8 : 2 * (k : ℝ) ≤ 2 * q := by exact_mod_cast (show 2*k ≤ 2*q by omega)
      have h9 : 2 * (l : ℝ) ≤ 2 * q := by exact_mod_cast (show 2*l ≤ 2*q by omega)
      have hs0 := sub_nonneg.mpr hs'
      rw [target]
      exact ⟨by linarith only [mul_le_mul_of_nonneg_left h4 hs, mul_le_mul_of_nonneg_left h5 hs0],
        by linarith only [mul_le_mul_of_nonneg_left h6 hs, mul_le_mul_of_nonneg_left h7 hs0],
        by linarith only [mul_le_mul_of_nonneg_left h8 hs, mul_le_mul_of_nonneg_left h9 hs0]⟩

lemma last_bound (h : Schedule m q ks r) (s : ℝ) (hs : s ≤ 1) (i : Fin ks.length)
    (hi : i.val + 1 = ks.length) : time s r ks i ≤ 12 * m := by
  have hl : (ks.drop i.val).length = ks.length - i.val := List.length_drop
  have hn := drop_nonempty i
  have hh := schedule_drop h i
  unfold time
  generalize ks.drop i.val = L at hl hn hh ⊢
  cases L with
  | nil => exact (hn rfl).elim
  | cons k L =>
    have he : L = [] := by
      rw [List.length_cons] at hl
      exact List.length_eq_zero_iff.mp (by omega)
    subst L
    have hr := hh.remainder.2
    cases hh with
    | step hk _ =>
      have := hk.upper
      simp only [List.sum_cons, List.sum_nil, add_zero] at this
      have h1 : (k : ℝ) ≤ r := by exact_mod_cast (show k ≤ r by omega)
      have h2 : (r : ℝ) < 3 * m := by exact_mod_cast hr
      rw [target]
      linarith only [h1, h2, mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg k)]

end LinearArboricity.Pool
