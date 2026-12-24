import LinearArboricity.Limit
import LinearArboricity.ErrorCost

/-! Exact error correction under the two walk estimates of §9.2.2. -/

open Finset
open scoped Classical

namespace LinearArboricity.Diffusion

universe u

variable {V : Type u} [Fintype V] {T R : V → V → ℝ} {a b d δ : ℝ} {m n : ℕ}

open Filter Topology

variable {h f : V → ℝ} {e : ℝ}

theorem Chain.solve (c : Chain T h) (h0 : ∀ x, |f x| ≤ a) (ha : 0 ≤ a)
    (hf : ∀ x, |act (steps T n) f x| ≤ e) (he : 0 ≤ e)
    (hb : 0 ≤ b) (hb' : b < 1) (hr : ∀ x, ∑ y, steps T m x y ≤ b) :
    ∃ z : V → ℝ, (∀ x, |z x| ≤ n*a + m*e/(1-b)) ∧ ∀ x, z x + act T z x = f x := by
  apply limit (fun k => correction T f (n+k*m))
  · intro k x
    have hh := sub_pos.mpr hb'
    exact (c.cost h0 ha hf he hb hb' hr k x).trans
      (add_le_add le_rfl (mul_le_of_le_one_right (by positivity)
        (sub_le_self _ (pow_nonneg hb _))))
  · intro x
    have hh : Tendsto (fun k : ℕ => b^k * e) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hb hb').mul_const e
    have hz (k : ℕ) : |error T f (n+k*m) x| ≤ b^k * e :=
      c.tail hf he hb hr k 0 x
    have hz' : Tendsto (fun k : ℕ => error T f (n+k*m) x) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (show Tendsto (fun k : ℕ => -(b^k * e)) atTop (𝓝 0) by simpa using hh.neg)
        hh (fun k => (abs_le.mp (hz k)).1) (fun k => (abs_le.mp (hz k)).2)
    simp_rw [residual]
    simpa using (tendsto_const_nhds (x := f x)).sub hz'

end LinearArboricity.Diffusion
