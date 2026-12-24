import LinearArboricity.SplitData

/-! Space for all ordinary tests. The real degree at a copy excludes
the stubs, which are always flexible. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential

universe u

variable {V J I : Type u} [Fintype V] [Fintype J] [Fintype I] {F : SimpleGraph V}
    {h n : V → ℝ} {S : V → Finset J} {R : I → Finset J} {D K : ℕ} {a c x : ℝ}

variable {T : V → Finset J}

theorem capacity (g : Transfer.Large K D) :
    2+2+orientCap D+Transfer.limit D ≤ colLimit (log D) := by
  have hh := g.log
  have hp : 1 ≤ log D := by linarith
  have hb : 4 * log D ^ 2 ≤ log D ^ 40 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith : 4 ≤ log D) (sq_nonneg _))
      (by rw [← pow_succ']; exact pow_le_pow_right₀ hp (by decide))
  have he := (limit_row g).trans (exp_le_exp.mpr hb)
  have hl := pow_le_pow_right₀ hp (show 2 ≤ 40 by decide)
  have h1 : 4 ≤ exp (log D ^ 40) := by
    nlinarith only [hl,add_one_le_exp (log D ^ 40),hh]
  have h2 : log D ^ 40 + 2 ≤ log D ^ 50 := by
    have hu : 4 * log D ^ 40 ≤ log D ^ 50 :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith : 4 ≤ log D)
        (pow_nonneg g.pos.le _)) (by rw [← pow_succ']; exact pow_le_pow_right₀ hp (by decide))
    linarith only [hu,one_le_pow₀ hp (n := 40)]
  unfold orientCap colLimit
  apply le_trans _ (exp_le_exp.mpr h2)
  rw [exp_add]
  linarith only [he,h1,mul_le_mul_of_nonneg_left (add_one_le_exp 2) (exp_pos (log D^40)).le]

omit [Fintype V] [Fintype J] [Fintype I] in
theorem flex_lower (g : Transfer.Large K D) {z : J → Bool}
    (hn : ∀ y, ((S y).card : ℝ) ≤ n y)
    (ho : Ordinary D n S T R (chance D) z) (y : V) :
    n y/(2*log D^500) ≤ flex n S z y := by
  have hp := g.pos
  have hx : 1 ≤ log D := by linarith only [g.log]
  have hc : 0 ≤ n y := (Nat.cast_nonneg _).trans (hn y)
  have he : copyMargin (log D) (n y) ≤ n y/(2*log D^500) :=
    div_le_div_of_nonneg_left hc (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) (by norm_num))
  have hs : share (chance D) false = 1 - 1 / log D ^ 500 := rfl
  have hb : 0 ≤ share (chance D) false := by
    rw [hs]
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (one_le_pow₀ hx))
  have ht := (abs_le.mp (ho.1.1 y false)).2
  have hh := mul_le_mul_of_nonneg_left (hn y) hb
  rw [hs] at ht hh
  change _ ≤ n y - hits (S y) z false
  have hq : (1 / log D^500) * n y = 2 * (n y/(2*log D^500)) := by ring
  linarith only [he,ht,hh,hq]

end LinearArboricity.Splitting
