import LinearArboricity.CountProtect

/-! A lower bound for each of the two sides, with the normalization
by the actual mass in §9. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Waiting
open Body Scale Stage

universe u

variable {V : Type u} [Fintype V] {d k : ℕ}
    {J : SimpleGraph V} {b : V → ℕ} {Y X : Finset V}

lemma weight_eighth (hd : Pool.Large d) (hj : Expander J d) :
    log d ^ 12 ≤ weight d J / 8 := by
  rw [le_div_iff₀ (by norm_num),mul_comm]
  refine le_trans ?_ (hj.lower hd.regular)
  rw [le_div_iff₀ (pow_pos hd.regular.pos _)]
  have he : L4 d ≤ (d : ℝ) :=
    (by simpa using pow_le_pow_right₀ hd.one (show 1 ≤ 33 by decide) :
      L4 d ≤ L4 d ^ 33).trans hd.growth.four_le
  have hp := zero_le_one.trans hd.growth.log_degree.le
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hd.regular.scale] : 8 ≤ L2 d)
    (pow_le_pow_left₀ hp hd.log 12) (by positivity) hd.regular.pos.le)
    (pow_nonneg hd.regular.pos.le 24)) ?_
  rw [← pow_succ',← pow_add]
  exact (pow_le_pow_right₀ hd.regular.one
    (show 12+1+24 ≤ 5000 by decide)).trans (hd.separate.trans he)

lemma Balanced.side_floor (h : Balanced J d k b) (hd : Pool.Large d)
    (hj : Expander J d) (hk : Stage.minimum d ≤ k) (hx : Sides J X)
    (hu : X ∪ Y = verts J) (ha : Disjoint X Y) :
    weight d J / 4 ≤ ∑ v ∈ X, (b v:ℝ)/(2*k) ∧
    weight d J / 4 ≤ ∑ v ∈ Y, (b v:ℝ)/(2*k) := by
  have hp : (0 : ℝ) < k := by exact_mod_cast ((minimum_power d).pos.trans_le hk)
  have low : weight d J / 2 ≤ ∑ v ∈ verts J, (b v:ℝ)/(2*k) := by
    rw [weight_verts,Body.sum_div]
    refine sum_le_sum fun v hv => ?_
    have hh : 8 ≤ (k : ℝ) * (1 / L2 d ^ 12) := by
      rw [← mul_div_assoc, mul_one, le_div_iff₀ (pow_pos hd.regular.pos _)]
      exact min_cost hd hk
    have hl := hh.trans (mul_le_mul_of_nonneg_left (hj.share_le hd.regular hv) hp.le)
    rw [le_div_iff₀ (by positivity)]
    linarith only [hl,(abs_le.mp (h.close v)).1]
  rw [← hu,sum_union ha] at low
  have he : (∑ v ∈ X, (b v:ℝ)/(2*k)) = ∑ v ∈ Y, (b v:ℝ)/(2*k) := by
    rw [← Body.sum_div,← Body.sum_div,← Nat.cast_sum,← Nat.cast_sum,h.sides X Y hx hu ha]
  constructor <;> linarith only [low,he]

end LinearArboricity.Waiting
