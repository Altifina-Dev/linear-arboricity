import LinearArboricity.PaymentEndSupply

/-! Margins for the final split. The cost-two level still has room
for a book update and two transfers. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Endgame

open Scale Body Waiting Splitting Fragments Terminal Terminal.Project
  Terminal.Links Terminal.Trace Terminal.Directions Terminal.Sequence Terminal.Free.Slots

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n m : ℕ}
    {W I U : Type u} [Fintype W] [Fintype I] [Fintype U]


lemma steps (b : Setup V) (hr : (r:ℝ) ≤ 10*log b.d) :
    ((r+1:ℕ):ℝ) ≤ L2 b.d^2 := by
  rw [Nat.cast_succ]
  refine le_trans ?_ ((pow_le_pow_right₀ b.large.sizes.log_degree.le
    (by decide : 2 ≤ 5000)).trans (b.large.sizes.log_le.trans
      (le_self_pow₀ b.large.regular.one (by decide))))
  nlinarith only [b.transfer.log,hr]

lemma rounds (b : Setup V) (hm : (m:ℝ) ≤ 9*b.C*log b.d) :
    ((m+2:ℕ):ℝ) ≤ 10*b.C*log b.d := by
  push_cast
  linarith only [hm,mul_le_mul_of_nonneg_right b.low b.transfer.pos.le,b.transfer.log]

lemma margin (b : Setup V) {α : ℝ} (ha : α ≤ iota b.w/2 + 100*b.C/log b.d^2) :
    α + 18/log b.d^3 ≤ iota b.w := by
  have hp := b.transfer.pos
  have hh := b.large.sizes.log_degree.le
  have hc : 0 ≤ b.C := zero_le_one.trans b.low
  have hu := b.scales.base 0
  have h := (hu.bound (C := 1000*b.C) (by linarith only [b.scales.log_bound,b.low])).trans hu.weak
  have h₁ : 100*b.C/log b.d^2 ≤ 100*b.C/log b.d :=
    div_le_div_of_nonneg_left (by positivity) hp (le_self_pow₀ hh (by decide))
  have h₂ : 18/log b.d^3 ≤ 18*b.C/log b.d :=
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 18) hp (le_self_pow₀ hh (by decide))).trans
      (div_le_div_of_nonneg_right (by linarith only [b.low]) hp.le)
  have h₃ : 2*(100*b.C/log b.d + 18*b.C/log b.d) ≤ 1000*b.C/log b.d := by
    rw [← add_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hc]) hp.le
  linarith only [ha,h₁,h₂,h₃,h]

lemma toll_margin (b : Setup V) (hr : (r:ℝ) ≤ 10*log b.d) :
    Channel.toll b.d (iota b.w/2) r + 18/log b.d^3 ≤ iota b.w := by
  apply margin b
  unfold Channel.toll
  apply add_le_add_left
  have hp := b.transfer.pos
  rw [pow_succ',← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hp).mpr
    (by linarith only [hr,mul_le_mul_of_nonneg_right b.low hp.le])) (sq_nonneg _)

end LinearArboricity.Payment.Endgame
