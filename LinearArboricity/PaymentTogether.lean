import LinearArboricity.PaymentReceiver

/-! Pair counts of the surviving tokens. The aggregate changes
by at most one, uniformly in the chosen pair of vertices. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ} {q t ε K ι : ℝ} {M G H : SimpleGraph V} {X Y S : Finset V}
    {T : I → Task V k} {r : ℕ} {v u : V} {j : I} {c : Fin k} {U : Finset (Finset V)} {a : Bool}
    {p : ∀ i, Plan (T i)} {w : Job p} {e : V × V} {x : Job p → V × V}

lemma sqrt_large (hd : Pool.Large d) : L2 d ^ 600 ≤ √(L4 d) := by
  apply Real.le_sqrt_of_sq_le
  rw [← pow_mul]
  exact (pow_le_pow_right₀ hd.regular.one (by decide : 600*2 ≤ 5000)).trans hd.separate

lemma product_slack (hd : Pool.Large d) (hk : Stage.minimum d ≤ k) :
    9 + L2 d ^ 2 * ((k:ℝ) / L4 d) ≤ k / √(L4 d) := by
  have hp := hd.pos
  have hh : 9 + L2 d ^ 2 ≤ √(L4 d) := by
    refine le_trans ?_ (sqrt_large hd)
    have h₁ := mul_le_mul_of_nonneg_right hd.regular.scale (sq_nonneg (L2 d))
    have h₂ := one_le_pow₀ (n := 2) hd.regular.one
    linarith only [h₁, h₂, (pow_le_pow_right₀ hd.regular.one (by decide : 3 ≤ 600))]
  have hl : 1 ≤ (k:ℝ) / L4 d := (one_le_div hp).mpr (minimum_four hd hk)
  calc
    _ ≤ (9 + L2 d ^ 2) * ((k:ℝ) / L4 d) := by linarith only [hl]
    _ ≤ √(L4 d) * ((k:ℝ) / L4 d) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by
      rw [← mul_div_assoc, div_eq_div_iff hp.ne' (Real.sqrt_pos.mpr hp).ne',
        mul_right_comm, ← sq, Real.sq_sqrt hp.le, mul_comm]

open Job

noncomputable def tokenJoint (p : ∀ i, Plan (T i)) (x : Job p → V × V)
    (j : I) (u v : V) :=
  (∑ c, (tokens p x j c u : ℝ) * tokens p x j c v) / 4

namespace Chosen

variable (h : Chosen T d r q t ε K ι X M U p x)
include h

lemma change (j : I) (u v : V) :
    |tokenJoint p x j u v - (T j).joint u v| ≤ 1 := by
  have hh (c) :
      |(tokens p x j c u : ℝ) * tokens p x j c v - (T j).tag c u * (T j).tag c v| ≤
        2 * ((loss p x j c u : ℝ) + loss p x j c v) := by
    have hu := h.available j c u
    have hv := h.available j c v
    have hn : (tokens p x j c u : ℝ) * tokens p x j c v ≤
        (T j).tag c u * (T j).tag c v := by
      exact_mod_cast Nat.mul_le_mul hu.1 hv.1
    have hl : (tokens p x j c u : ℝ) ≤ 2 := by exact_mod_cast hu.1.trans hu.2
    have hr : ((T j).tag c v : ℝ) ≤ 2 := by exact_mod_cast hv.2
    have he (v) : ((T j).tag c v : ℝ) = tokens p x j c v + (loss p x j c v : ℝ) := by
      exact_mod_cast (h.counts j c v).symm
    rw [abs_of_nonpos (sub_nonpos.mpr hn),he u]
    have hx := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) (loss p x j c u))
    have hy := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) (loss p x j c v))
    linarith only [hx,hy,congrArg (fun z : ℝ => z * tokens p x j c u) (he v)]
  rw [tokenJoint, Task.joint, ← sub_div, ← sum_sub_distrib, abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 4), div_le_iff₀ (by norm_num)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s := univ) (fun c _ => hh c)).trans ?_)
  rw [← mul_sum, sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum]
  have hl : ((∑ c, loss p x j c u : ℕ) : ℝ) ≤ 1 := by exact_mod_cast h.single _ _
  have hr : ((∑ c, loss p x j c v : ℕ) : ℝ) ≤ 1 := by exact_mod_cast h.single _ _
  linarith only [hl,hr]

theorem together (j : I) (u : V) :
    ∃ B : Finset V, (B.card : ℝ) ≤ L4 d ∧
      ∀ v, (T j).J.Adj u v → v ∉ B →
      |tokenJoint p x j u v - k * share d (T j).J u * share d (T j).J v| ≤
        2 * k / √(L4 d) := by
  have hd := h.inputs.large
  have hh := h.inputs.data j
  obtain ⟨δ, hn, hu, he⟩ := hh.product
  let B := univ.filter (fun v => k / √(L4 d) < δ u v)
  have hp := hd.pos
  have hk := hp.trans_le (minimum_four hd hh.stages)
  refine ⟨B, ?_, ?_⟩
  · have hl : ∑ _v ∈ B, (k:ℝ) / √(L4 d) ≤ ∑ v ∈ B, δ u v :=
      sum_le_sum fun v hv => (mem_filter.mp hv).2.le
    have hm := hl.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ B)
      (fun v _ _ => hn u v)).trans ((hu u).trans (mul_le_mul_of_nonneg_left (sqrt_large hd)
        (Nat.cast_nonneg _))))
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (Real.sqrt_pos.mpr hp),
      mul_assoc,← sq,Real.sq_sqrt hp.le,mul_comm (k:ℝ)] at hm
    exact le_of_mul_le_mul_right hm hk
  · intro v hv hB
    have hb : δ u v ≤ k / √(L4 d) :=
      not_lt.mp fun he => hB (mem_filter.mpr ⟨mem_univ _,he⟩)
    have hl := abs_sub_le (tokenJoint p x j u v) ((T j).joint u v)
      (k * share d (T j).J u * share d (T j).J v)
    rw [mul_div_assoc]
    linarith only [hl, h.change j u v, he u v hv.ne, hb, product_slack hd hh.stages]

end Chosen
end LinearArboricity.Payment
