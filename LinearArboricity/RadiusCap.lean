import LinearArboricity.ChildCounts

/-! Each edge affects at most one outgoing test for a given center.
The number of possible centers fits the overlap allowance. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential Scale

universe u

variable {V C : Type u} [Fintype V] [Fintype C] {G H : SimpleGraph V}
    {D K : ℕ} {a : V → V → ℕ} {E : Finset (Sym2 V)}
    {x y v : V} {e : Sym2 V}

theorem radius_cap (d : Transfer.Large K D) :
    (((D+1) ^ Body.radius D : ℕ) : ℝ) ≤ orientCap D := by
  have hd := d.cover.pos
  have hl := d.log
  have ho : 1 ≤ log D := by linarith
  have hp := d.pos
  have hd' : 2 ≤ D := by exact_mod_cast (show 1 < (D : ℝ) from d.growth.degree)
  have he : D + 1 ≤ D ^ 2 := by nlinarith
  refine le_trans (Nat.cast_le.mpr (Nat.pow_le_pow_left he (Body.radius D))) ?_
  rw [← pow_mul,Nat.cast_pow,orientCap,← Real.log_le_iff_le_exp (by positivity),
    Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
  have hx : (Body.radius D : ℝ) ≤ 2 * log D ^ 32 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ log D ^ 32 by positivity)
    unfold Body.radius
    linarith only [hc,one_le_pow₀ ho (n := 32)]
  calc
    _ ≤ 4 * (log D ^ 32 * log D) := by
      linarith only [mul_le_mul_of_nonneg_right hx hp.le]
    _ ≤ log D * (log D ^ 32 * log D) :=
      mul_le_mul_of_nonneg_right (by linarith only [hl]) (by positivity)
    _ ≤ _ := by
      rw [← pow_succ,← pow_succ']
      exact pow_le_pow_right₀ ho (by decide)

end LinearArboricity.Splitting
