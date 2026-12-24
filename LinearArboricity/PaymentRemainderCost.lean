import LinearArboricity.PaymentChange

/-! The three contributions to local density are small on the
primed scale, including the additive rounding errors. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Body Scale Waiting Splitting Terminal

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k : ℕ}
    {G H L M : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η : ℝ}


lemma leftover_rate (h : Pool.Large d) : L4 d ^ (-(1:ℝ)/300) ≤ 1 / L2 d := by
  have hh : L2 d ^ 300 ≤ L4 d :=
    (pow_le_pow_right₀ h.regular.one (by decide : 300 ≤ 5000)).trans h.separate
  have hr := Real.rpow_le_rpow (pow_nonneg h.regular.pos.le _) hh
    (by norm_num : 0 ≤ (1:ℝ)/300)
  rw [← Real.rpow_natCast_mul h.regular.pos.le,
    show ((300:ℕ):ℝ) * (1/300) = 1 by norm_num,Real.rpow_one] at hr
  rw [neg_div,Real.rpow_neg h.pos.le,← one_div]
  exact one_div_le_one_div_of_le h.regular.pos hr

variable (b : Setup V)

lemma last_quota : b.quota b.last ≤ 2*b.n := by
  have hh := Pool.schedule_drop b.schedule b.last
  have hi := b.last_index
  have hl : (b.ks.drop b.last.val).length = 1 := by rw [List.length_drop]; omega
  unfold Setup.quota Waiting.budget
  generalize b.ks.drop b.last.val = L at hl hh ⊢
  cases L with
  | nil => simp at hl
  | cons k ks =>
    rw [List.length_cons] at hl
    have he : ks = [] := List.length_eq_zero_iff.mp (by omega)
    subst ks
    simp only [List.sum_cons,List.sum_nil,add_zero] at hh ⊢
    cases hh with
    | step hs _ => exact_mod_cast (show k+b.n ≤ 2*b.n by have := hs.upper; omega)

lemma last_duration : b.time b.last ≤ 6*b.n := by
  have he : (2:ℝ)*Stage.minimum b.d ≤ b.n := by exact_mod_cast b.schedule.remainder.1
  exact (Pool.last_bound b.schedule _ b.large.tau.2 _ b.last_index).trans (by linarith only [he])

noncomputable def freeCost := 2 * L4 b.d ^ (-(1:ℝ)/300) * b.quota b.last

lemma free_small : freeCost b ≤ 4*b.n/L2 b.d := by
  have hp := b.large.regular.pos
  have hh : 0 ≤ b.quota b.last := Nat.cast_nonneg _
  have ht := mul_le_mul (mul_le_mul_of_nonneg_left (leftover_rate b.large)
    (by norm_num : (0:ℝ) ≤ 2)) (last_quota b) hh (by positivity)
  exact ht.trans_eq (by ring)

lemma spare_room {m : ℕ} (hm : m ≤ 4999) : L2 b.d ^ m ≤ b.n / L2 b.d := by
  rw [le_div_iff₀ b.large.regular.pos,← pow_succ]
  exact ((pow_le_pow_right₀ b.large.regular.one (show m+1 ≤ 5000 by omega)).trans
    b.large.separate).trans (floor_n b)

noncomputable def density := outBound b.d b.ks.length b.n + (3/L2 b.d * b.n + 16) +
  (2*(Pool.cap b.d:ℝ) + 1) + freeCost b

lemma density_cost : density b ≤ 64*b.n / L2 b.d := by
  have hp := b.large.regular.pos
  have h0 : 1 ≤ (b.n:ℝ)/L2 b.d := by simpa using spare_room b (m := 0) (by decide)
  have hc : (Pool.cap b.d:ℝ) ≤ b.n / L2 b.d + 1 :=
    (Nat.ceil_lt_add_one (pow_nonneg hp.le 3000)).le.trans
      (add_le_add_right (spare_room b (m := 3000) (by decide)) _)
  have he := (pow_le_pow_left₀ b.transfer.pos.le b.large.log 199).trans
    (spare_room b (by decide))
  have hl := toll_le b.transfer (show (b.ks.length:ℝ) ≤ 10*log b.d by
    linarith only [b.length,b.transfer.pos])
  have ht : 1+toll b.d b.ks.length ≤ 2 := by
    have hu : 160/log b.d ≤ 1 :=
      (div_le_one b.transfer.pos).mpr (by linarith only [b.transfer.log])
    linarith only [hu,hl]
  have h1 := mul_le_mul_of_nonneg_right ht (show (0:ℝ) ≤ 8*b.n/L2 b.d^10 by positivity)
  have h2 := div_le_div_of_nonneg_left (show 0 ≤ 8*(b.n:ℝ) by positivity) hp
    (le_self_pow₀ b.large.regular.one (by decide : 10 ≠ 0))
  unfold density outBound
  have hf := free_small b
  simp only [div_eq_mul_inv] at h1 h2 h0 hc he hf ⊢
  linarith only [h1,h2,h0,hc,he,hf]

lemma density_sparse (h : Narrow b.d) (hp : Pool.Large (size b)) :
    2*density b < cutoff (size b) := by
  have ht : 4096*L2 (size b)^11 ≤ L2 b.d := by
    have hl := mul_le_mul_of_nonneg_right (constant hp) (pow_nonneg hp.regular.pos.le 11)
    rw [← pow_add] at hl
    exact hl.trans (two_compare b h)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (density_cost b) (by norm_num)) ?_
  rw [cutoff,← mul_div_assoc,div_lt_div_iff₀ b.large.regular.pos
    (pow_pos hp.regular.pos 11)]
  have he : (b.n:ℝ) ≤ size b := by exact_mod_cast (show b.n ≤ size b by unfold size; omega)
  have hl := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (size b))
  have hm := mul_le_mul_of_nonneg_right he (pow_nonneg hp.regular.pos.le 11)
  have hs := mul_pos (zero_lt_one.trans (positive_size b)) (pow_pos hp.regular.pos 11)
  linarith only [hl,hm,hs]

end LinearArboricity.Payment.Prime
