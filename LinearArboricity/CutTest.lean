import LinearArboricity.CutTestSample
import LinearArboricity.CutTransfer

/-! Reducing all cuts in a prescribed range to the linear tests of §3.6. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cut

variable {U V Y I : Type*} [Fintype U] [Fintype V] {W : U → V → ℝ} {r t : ℝ} {m : ℕ}

theorem Bounds.small (b : Bounds W r t) {s : V → ℝ} (hs : ∀ v, 0 ≤ s v)
    (hm : ∑ v, s v ≤ √t) (u : U) : phi (mixture W s u) = 0 := by
  have hr := b.pos
  have ht := b.time
  have he : 2 * r ≤ √t := by
    refine le_trans (mul_le_mul_of_nonneg_right b.large hr.le) ?_
    rw [← sq]
    exact (pow_le_pow_right₀ b.one (by decide : 2 ≤ 50)).trans b.root
  apply phi_zero
  have hu : mixture W s u ≤ r / t * √t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ r/t))
    rw [mul_sum]
    exact sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (b.entries u v) (hs v)
  refine hu.trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ ht (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg t), Real.sq_sqrt ht.le]

theorem Bounds.all_tests (b : Bounds W r t) {ξ : U → ℝ} (hξ : ∀ u, |ξ u| ≤ r)
    (tests : Tests W r t m ξ) {s : V → ℝ} (hs : ∀ v, 0 ≤ s v)
    (hm : ∑ v, s v ≤ m * √t) :
    |∑ u, ξ u * phi (mixture W s u)| ≤ 2 / r^5 * ∑ v, s v := by
  have hr := b.pos
  have ht := b.time
  have hp := Real.sqrt_pos.mpr ht
  have hu := sum_nonneg (s := univ) (fun v _ ↦ hs v)
  by_cases h : ∑ v, s v ≤ √t
  · simp only [b.small hs h, mul_zero, sum_const_zero, abs_zero]
    positivity
  let k := ⌈(∑ v, s v) / √t⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (div_pos (hp.trans (not_le.mp h)) hp)
  have hkm : k ≤ m := Nat.ceil_le.mpr ((div_le_iff₀ hp).mpr hm)
  have hk₁ : ∑ v, s v ≤ k * √t := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hk₂ : (k : ℝ) * √t ≤ 2 * ∑ v, s v := by
    have hc : (k : ℝ) < (∑ v, s v) / √t + 1 := Nat.ceil_lt_add_one (by positivity)
    have he := (lt_div_iff₀ hp).mp (sub_lt_iff_lt_add.mpr hc)
    linarith only [he, h]
  obtain ⟨f, hf⟩ := b.sample hs hk hk₁
  have ha : ((active (mixture W s)).card : ℝ) ≤ 2*r*k*√t := by
    refine le_trans (active_bound _ (fun u ↦ sum_nonneg fun v _ ↦
      mul_nonneg (b.nonneg _ _) (hs v))) ?_
    linarith only [b.mixture_sum hs, mul_le_mul_of_nonneg_left hk₁ hr.le]
  have he := b.aggregate hξ (b.vector_active f) ha hf
  have hh := tests k hk hkm _ (mem_image_of_mem _ (mem_univ f))
  have hd : 2 * (1/r^6 * k * √t) ≤ 2/r^5 * ∑ v, s v := by
    field_simp
    linarith only [hk₂, mul_le_mul_of_nonneg_right b.large hu]
  simp_rw [mul_comm (ξ _)]
  rw [abs_le]
  obtain ⟨he₁, he₂⟩ := abs_le.mp he
  obtain ⟨hh₁, hh₂⟩ := abs_le.mp hh
  constructor <;> linarith only [he₁, he₂, hh₁, hh₂, hd]

theorem Bounds.response (b : Bounds W r t) {ξ : U → ℝ} (hξ : ∀ u, |ξ u| ≤ r)
    (tests : Tests W r t m ξ) (R : Side V Y) (S : Finset Y)
    (hm : total R S ≤ m * √t) :
    |Cut.response W R ξ S| ≤ 2 / r^5 * total R S := by
  have he := b.all_tests hξ tests (grouped_nonneg R S) (by rwa [grouped_sum])
  simpa only [mixture, grouped_level, grouped_sum, Cut.response] using he

theorem Bounds.response_sum (b : Bounds W r t) (A : Finset I) (ha : (A.card : ℝ) ≤ r)
    (ξ : I → U → ℝ) (hξ : ∀ i ∈ A, ∀ u, |ξ i u| ≤ r)
    (tests : ∀ i ∈ A, Tests W r t m (ξ i)) (R : Side V Y) (S : Finset Y)
    (hm : total R S ≤ m * √t) :
    |Cut.response W R (fun u ↦ ∑ i ∈ A, ξ i u) S| ≤ 2 / r^4 * total R S := by
  have hr := b.pos
  have ht := total_nonneg R S
  unfold Cut.response
  simp only [sum_mul]
  rw [sum_comm]
  refine le_trans (abs_sum_le_sum_abs _ _) ((sum_le_sum
    (fun i hi ↦ b.response (hξ i hi) (tests i hi) R S hm)).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq (by field_simp)

end LinearArboricity.Cut
