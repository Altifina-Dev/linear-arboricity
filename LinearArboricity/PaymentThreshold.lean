import LinearArboricity.PaymentRemainderCost
import LinearArboricity.PaymentAssemble

/-! Uniform numerical hypotheses for the two kinds of split. The
original degree threshold and the lower bound on ω are independent
of the graph order, the schedule, and the number of stages. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Body Scale Waiting Splitting Terminal

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k : ℕ}
    {G H L M : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η : ℝ}


variable {D : ℕ} {ε θ : ℝ} {b : Setup V}

structure Ready (D : ℕ) (ε K : ℝ) (b : Setup V) : Prop where
  growth : Growth 60000000 b.d
  adequate : Frame.Adequate.{u} b.d
  narrow : Narrow b.d
  large : Pool.Large (size b)
  floor : D ≤ size b
  first : iota b.w ≤ b.θ/1000
  next : 32*iota b.w ≤ ε
  loss : K/log (size b) ≤ iota b.w/4

lemma lower_margin (b : Setup V) : 1 / log (size b)^((1:ℝ)/16) ≤ iota b.w := by
  have hh : log b.w ≤ base b.d :=
    Real.log_le_log (zero_lt_one.trans b.scales.positive) b.scales.degree
  have hr := Real.rpow_le_rpow (pow_nonneg b.scales.logpos.le 4)
    ((pow_le_pow_left₀ b.scales.logpos.le hh 4).trans (low_log b))
    (by norm_num : (0:ℝ) ≤ 1/16)
  rw [← Real.rpow_natCast_mul b.scales.logpos.le,
    show ((4:ℕ):ℝ)*(1/16) = 1/4 by norm_num] at hr
  rw [iota,neg_div,Real.rpow_neg b.scales.logpos.le,← one_div]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos b.scales.logpos _) hr

lemma loss_margin (b : Setup V) (hk : 4*K ≤ log b.w) :
    K/log (size b) ≤ iota b.w/4 := by
  have hh : log b.w ≤ base b.d :=
    Real.log_le_log (zero_lt_one.trans b.scales.positive) b.scales.degree
  have hr := (pow_le_pow_left₀ b.scales.logpos.le hh 4).trans (low_log b)
  have he := (pow_le_pow_right₀ b.scales.one (by decide : 2 ≤ 4)).trans hr
  have hp := zero_lt_one.trans_le (low_one b)
  have hs : 1/log b.w ≤ iota b.w := by
    rw [iota,neg_div,Real.rpow_neg b.scales.logpos.le,← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos b.scales.logpos _)
      ((Real.rpow_le_rpow_of_exponent_le b.scales.one (by norm_num : (1:ℝ)/4 ≤ 1)).trans_eq
        (Real.rpow_one _))
  refine le_trans ?_ (div_le_div_of_nonneg_right hs (by norm_num))
  rw [div_div, div_le_div_iff₀ hp (by have := b.scales.logpos; positivity)]
  linarith only [he,mul_le_mul_of_nonneg_right hk b.scales.logpos.le]

lemma at_size (b : Setup V) : b.w ≤ size b := by
  exact b.scales.degree.trans (b.large.log.trans ((four_lower b.large).trans (floor_degree b)))

lemma small_iota (b : Setup V) {t : ℝ} (ht : 0 < t)
    (hw : exp ((1/t)^4) ≤ b.w) : iota b.w ≤ t := by
  have hh := Real.log_le_log (Real.exp_pos _) hw
  rw [Real.log_exp] at hh
  have he := Real.rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 1/t),
    show ((4:ℕ):ℝ)*(1/4) = 1 by norm_num,Real.rpow_one] at he
  rw [iota,neg_div,Real.rpow_neg b.scales.logpos.le,← one_div]
  exact (one_div_le_one_div_of_le (by positivity) he).trans_eq (by field_simp)

lemma eventually_ready (D : ℕ) (K : ℝ) (hε : 0 < ε) (hθ : 0 < θ) :
    ∃ (W : ℝ) (D' : ℕ), ∀ {V : Type u} [Fintype V] (b : Setup V),
      b.θ = θ → W ≤ b.w → D' ≤ b.d → Ready D ε K b := by
  obtain ⟨A,hA⟩ := eventually_growth 60000000
  obtain ⟨B,hB⟩ := Frame.eventually_adequate.{u}
  obtain ⟨C,hC⟩ := eventually_narrow
  obtain ⟨E,hE⟩ := Pool.eventually_large
  refine ⟨max ((max E D:ℕ):ℝ) (max (exp (4*K)) (max (exp ((1/(θ/1000))^4))
    (exp ((1/(ε/32))^4)))),max A (max B C),?_⟩
  intro V _ b he hw hd
  obtain ⟨ha,hb,hc⟩ := And.imp_right max_le_iff.mp (max_le_iff.mp hd)
  obtain ⟨hu,hw⟩ := max_le_iff.mp hw
  obtain ⟨hk,hw⟩ := max_le_iff.mp hw
  obtain ⟨ht,hl⟩ := max_le_iff.mp hw
  obtain ⟨he',hd'⟩ := max_le_iff.mp (Nat.cast_le.mp (hu.trans (at_size b)))
  refine ⟨hA _ ha,hB _ hb,hC _ hc,hE _ he',hd',?_,?_,?_⟩
  · rw [he]
    exact small_iota b (by positivity) ht
  · linarith only [small_iota b (by positivity : (0:ℝ) < ε/32) hl]
  · exact loss_margin b ((Real.le_log_iff_exp_le (zero_lt_one.trans b.scales.positive)).mpr hk)

end LinearArboricity.Payment.Prime
