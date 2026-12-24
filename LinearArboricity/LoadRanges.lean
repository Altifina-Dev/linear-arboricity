import LinearArboricity.LoadTable
import LinearArboricity.Growth

/-! Sufficient inequalities for the lengths and the ratios of Table 1.
The remainder parameter may vary between the minimum cost and d. -/

open Real

namespace LinearArboricity.Cycles

structure Range (d : ℕ) (s : ℝ) : Prop where
  lower : log d ^ 201 ≤ s
  upper : s ≤ (d : ℝ) ^ 2

structure Sizes (d : ℕ) (θ τ Λ d' : ℝ) : Prop where
  big : (2 : ℝ) ≤ d
  log_degree : 1 ≤ log d
  log_remainder : 1 ≤ log d'
  pos : 0 < τ
  small : τ ≤ 1
  lambda : 1 ≤ Λ
  fits : Λ ^ 260 ≤ d
  many : 100 * log d ^ 201 ≤ τ ^ 2 * d
  low : 100 * log d ^ 201 ≤ d'
  high : d' ≤ d
  first : 40000 ≤ θ * log d
  second : 40000 ≤ θ * Λ
  last : 40000 ≤ θ * log d'

variable {d : ℕ} {θ τ Λ d' : ℝ}

theorem Sizes.power (h : Sizes d θ τ Λ d') : τ ^ 2 * d ≤ d := by
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ h.pos.le h.small)

theorem Sizes.log_power (h : Sizes d θ τ Λ d') : log d ^ 10 ≤ d := by
  have hh := one_le_pow₀ (n := 201) h.log_degree
  exact (pow_le_pow_right₀ h.log_degree (by decide : 10 ≤ 201)).trans
    (by linarith only [hh, h.many, h.power])

theorem Sizes.rem_pos (h : Sizes d θ τ Λ d') : 0 < d' := by
  linarith only [h.low, one_le_pow₀ (n := 201) h.log_degree]

theorem Sizes.large_range (h : Sizes d θ τ Λ d') (hp : 0 < θ) (ht : θ < 1 / 10) :
    Range d ((1 + 0.4 * θ) * τ * d) := by
  have hh : τ ^ 2 ≤ τ := by simpa using pow_le_pow_of_le_one h.pos.le h.small (by decide : 1 ≤ 2)
  have he := h.pos
  have h1 : τ ^ 2 ≤ (1 + 0.4 * θ) * τ :=
    hh.trans (le_mul_of_one_le_left he.le (by linarith))
  have h2 : (1 + 0.4 * θ) * τ ≤ (d : ℝ) :=
    (mul_le_of_le_one_right (by positivity) h.small).trans (by linarith [h.big])
  refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg d)), ?_⟩
  · linarith only [h.many, one_le_pow₀ (n := 201) h.log_degree]
  · rw [sq]
    exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg d)

theorem Sizes.range (h : Sizes d θ τ Λ d') {x y : ℝ} (hx : 100 * log d ^ 201 ≤ x)
    (hx' : x ≤ d) (hy : 1 ≤ y) (hy' : y ≤ d) : Range d (x * y / 100) := by
  have hh : 0 ≤ x := by linarith only [hx, one_le_pow₀ (n := 201) h.log_degree]
  refine ⟨?_, ?_⟩
  · linarith only [hx, le_mul_of_one_le_right hh hy]
  · linarith only [mul_le_mul hx' hy' (by linarith) (Nat.cast_nonneg d), sq_nonneg (d : ℝ)]

theorem Sizes.small_range (h : Sizes d θ τ Λ d') :
    Range d (τ ^ 2 * d * Λ ^ 260 / 100) :=
  h.range h.many h.power (one_le_pow₀ h.lambda) h.fits

theorem Sizes.stage_range (h : Sizes d θ τ Λ d') :
    Range d (d * log d ^ 10 / 100) :=
  h.range (h.many.trans h.power) le_rfl (one_le_pow₀ h.log_degree) h.log_power

theorem Sizes.rest_range (h : Sizes d θ τ Λ d') :
    Range d (d' * log d' ^ 10 / 100) :=
  h.range h.low h.high (one_le_pow₀ h.log_remainder)
    ((pow_le_pow_left₀ (one_pos.le.trans h.log_remainder)
      (Real.log_le_log h.rem_pos h.high) 10).trans h.log_power)

theorem ratio_le {b x : ℝ} (hb : b ≤ 400) (hx : 1 ≤ x) (ht : 0 < θ)
    (h : 40000 ≤ θ * x) {j : ℕ} (hj : 1 ≤ j) :
    b / x ^ j ≤ θ / 100 := by
  have hp := lt_of_lt_of_le zero_lt_one hx
  have hh : x ≤ x ^ j := by simpa using pow_le_pow_right₀ hx hj
  rw [div_le_iff₀ (by positivity)]
  linarith only [hb, h, mul_le_mul_of_nonneg_left hh ht.le]

end LinearArboricity.Cycles
