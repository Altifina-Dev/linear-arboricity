import LinearArboricity.SplitLevel
import LinearArboricity.EndPotential

/-! The changing weight of a witness along a branch of the splitting
tree. The same scale applies to both children. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential Scale

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {E : Finset (Sym2 V)}
    {D K j g : ℕ} {a α k m : ℝ}

noncomputable def sigma (D j : ℕ) (m k : ℝ) :=
  2 * m / ((1 + 4 * chance D)^j * k)

noncomputable def beta (D j : ℕ) :=
  exp (-(excess D : ℝ) / 3 * log (L2 D) + 2 * j * log D ^ 3)

theorem beta_step (D j : ℕ) : beta D (j+1) = beta D j * exp (2 * log D^3) := by
  unfold beta
  rw [← exp_add,Nat.cast_add,Nat.cast_one]
  congr 1
  ring

theorem sigma_step (D j : ℕ) (hm : 0 < m) (hk : 0 < k) (ha : 1/4 ≤ a) :
    (a + chance D) * sigma D (j+1) m (a*k) ≤ sigma D j m k := by
  have hp : 0 ≤ chance D := by unfold chance; positivity
  have ha' : 0 < a := by linarith
  unfold sigma
  rw [pow_succ]
  field_simp
  nlinarith only [ha,hp]

theorem sigma_first (D : ℕ) (hm : m ≤ L2 D^2) (hk : (D : ℝ) / L2 D ≤ k)
    (hd : (0 : ℝ) < D) : sigma D 0 m k ≤ 2 * L2 D ^ 3 / D := by
  have hl : 0 < L2 D := exp_pos _
  have hx := (div_pos hd hl).trans_le hk
  rw [sigma,pow_zero,one_mul,div_le_div_iff₀ hx hd]
  rw [div_le_iff₀ hl] at hk
  linarith only [mul_le_mul_of_nonneg_right hm hd.le,
    mul_le_mul_of_nonneg_left hk (sq_nonneg (L2 D))]

theorem chance_bounds (g : Transfer.Large K D) :
    0 ≤ chance D ∧ chance D ≤ 1 := by
  have hp := g.pos
  have hx := g.log
  unfold chance
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith))⟩

theorem sigma_pos (D j : ℕ) (hm : 0 < m) (hk : 0 < k) : 0 ≤ sigma D j m k := by
  unfold sigma chance
  positivity

end LinearArboricity.Splitting
