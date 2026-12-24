import LinearArboricity.WaitingKeep

/-! Concentration of retained sample scores and permitted defects, with
signed scores allowed. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Terminal
open LocalLemma Sampling

variable {V E : Type*} [Fintype E] {F S : Finset E} {r : E → V} {m : E → E}
    {p a t u H : ℝ} {w : E → ℝ}

lemma Pairing.change (h : Pairing F r m) (ha : 0 ≤ a) (hw : ∀ i ∈ S, |w i| ≤ a) :
    Changes (kept_weight m S w) (S.image (key m)) (fun _ => 2*a) := by
  intro j _ x y he
  let f (z : E → Option Bool) (i : E) := if i ∈ kept m z then w i else 0
  have hh (i) (hi : i ∈ S) :
      |f x i - f y i| ≤ if key m i = j then a else 0 := by
    by_cases hj : key m i = j
    · rw [if_pos hj]
      unfold f
      split <;> split <;> simp [ha,hw i hi]
    · rw [if_neg hj]
      simp only [f, kept, mem_filter, he _ hj, sub_self, abs_zero, le_refl]
  unfold kept_weight
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hh).trans ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.fiber S j) ha

theorem Pairing.tail (h : Pairing F r m) (ha : 0 ≤ a) (hw : ∀ i ∈ S, |w i| ≤ a)
    (hp : 0 ≤ p) (hp' : p ≤ 1/2) (ht : 0 ≤ t)
    (hh : H + t^2/8*(S.card * (2*a)^2) ≤ t*u) :
    mean (weight (fun _ : E => pairLaw p))
      (fun x => if u < |kept_weight m S w x - p*(∑ i ∈ S, w i)| then 1 else 0) ≤
      2 * exp (-H) := by
  have he : H + t^2/8*(∑ _j ∈ S.image (key m), (2*a)^2) ≤ t*u := by
    rw [sum_const, nsmul_eq_mul]
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) (sq_nonneg _))
      (by positivity))) hh
  refine hoeffding_tail (fun _ => pair_law_pos hp hp') (fun _ => pair_law_sum _)
    (kept_read m S w) (h.change ha hw) ht he _ ?_
  intro x hx
  rw [kept_mean]
  exact le_of_lt hx

variable {g : Signs.Ends E V} {U A : Finset V} {b : E → Bool}

noncomputable def fee (g : Signs.Ends E V) (b : E → Bool) (m : E → E)
    (Y : Finset V) (e : E) : ℝ := ((Y ∩ permits g b m e).card : ℝ)

omit [Fintype E] in
lemma fee_le (g : Signs.Ends E V) (b : E → Bool) (m : E → E) (Y : Finset V) (e : E) :
    |fee g b m Y e| ≤ 2 := by
  unfold fee
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast ((card_le_card inter_subset_right).trans
    (show (permits g b m e).card ≤ 2 from (card_insert_le _ _).trans (by simp)))

omit [Fintype E] in
lemma fee_sum (g : Signs.Ends E V) (F : Finset E) (b : E → Bool) (m : E → E)
    (Y : Finset V) : ∑ e ∈ F, fee g b m Y e =
      ∑ v ∈ Y, ((requests g F b m v).card : ℝ) := by
  have he (e) : fee g b m Y e =
      ∑ v ∈ Y, if v ∈ permits g b m e then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hh : (Y.filter fun v => v ∈ permits g b m e) = Y ∩ permits g b m e := by
      ext
      simp
    rw [hh]
    rfl
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl

omit [Fintype E] in
lemma Spans.fees (h : Spans g S A U F b)
    (a : Pairing F (fun e => g e (!(b e))) m) (Y : Finset V) :
    ∑ e ∈ F, fee g b m Y e ≤ Y.card * (3 : ℝ) := by
  rw [fee_sum]
  have hh := sum_le_sum (s := Y) (fun v _ =>
    (show ((requests g F b m v).card : ℝ) ≤ 3 by exact_mod_cast h.requests_le a v))
  simpa [nsmul_eq_mul] using hh

lemma held (g : Signs.Ends E V) (F : Finset E) (b : E → Bool) (m : E → E)
    (Y : Finset V) (x : E → Option Bool) :
    ((Y.filter fun v => ¬ Disjoint (kept m x) (requests g F b m v)).card : ℝ) ≤
      kept_weight m F (fee g b m Y) x := by
  rw [kept_weight, ← sum_filter, fee_sum]
  let T := Y.filter (fun v => ¬ Disjoint (kept m x) (requests g F b m v))
  let G := F.filter fun i => i ∈ kept m x
  have hp (v) (hv : v ∈ T) : (1 : ℝ) ≤ (requests g G b m v).card := by
    obtain ⟨i,hi,hr⟩ := not_disjoint_iff.mp (mem_filter.mp hv).2
    obtain ⟨hf,hh⟩ := mem_filter.mp hr
    exact_mod_cast (show 1 ≤ (requests g G b m v).card from
      card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨hf,hi⟩,hh⟩⟩)
  have he := sum_le_sum hp
  rw [sum_const,nsmul_eq_mul,mul_one] at he
  exact he.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
    Nat.cast_nonneg _)

end LinearArboricity.Terminal
