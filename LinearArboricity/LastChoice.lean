import LinearArboricity.TagJoint
import LinearArboricity.SeatLaw

/-! All four types of tag tests at one level, with optional simultaneous extra exclusions. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Body Scale Payment

universe u

variable {W V J I : Type u} [Fintype W] [Fintype V] [Fintype J] [Fintype I]
    {E : Type*} {T : J → I → V → Finset E} {name : E → W} {cap : J → ℝ}
    {d K : ℕ} {D : J → Task V K} {q t k N : ℝ}

open LocalLemma Sampling

theorem checked_true (d : ℕ) :
    Checked d (fun _ : W → Bool => True) := by
  refine ⟨ULift.{u} Empty,inferInstance,fun _ => ∅,fun _ _ => 0,fun _ => 0,fun i =>
    i.down.elim,fun i => i.down.elim,fun i => i.down.elim,fun i => i.down.elim,
    fun i => i.down.elim,?_,by simp⟩
  intro j
  simp [allowance]
  positivity

theorem Law.last {m : ℕ} {large : J → Prop} {B : (W → Bool) → Prop}
    (h : Law T name 2 K (lastCap d large) ((d:ℝ)^m)) (hz : Subjects D d q t)
    (ht : ∀ j i v, v ∉ verts (D j).J → T j i v = ∅)
    (hm : (m:ℝ) ≤ L2 d ^ 2000) (X : Finset V) (bit : E → Bool)
    {u : ℝ} (hb : DirectTests (fun _ : W => coin (1/2)) B u (d^5))
    (hu : u ≤ allowance d/4) :
    ∃ x, LevelTests D d q t 2 X T name bit x ∧ B x := by
  have hd := hz.large
  have he (j) : lastCap d large j ≤ L2 d ^ 600 + 2 := by
    unfold lastCap
    split
    · exact le_add_of_nonneg_left (pow_nonneg hd.regular.pos.le _)
    · exact le_rfl
  have hz' := h.regime hz he (by positivity) (width_power hd hm)
  obtain ⟨x,hx,_,hb'⟩ := h.joint hz X bit he hz' ht (checked_true d) hb hu (by simp)
  exact ⟨x,hx,hb'⟩

theorem trace_bound (h : 1000 ≤ Real.log d) :
    exp (-(2/3)*(Real.log d)^3) ≤ allowance d/4 := by
  have hd : 0 < (d:ℝ) := by
    by_contra! hh
    have := le_antisymm hh (Nat.cast_nonneg _)
    rw [this,log_zero] at h
    norm_num at h
  rw [allowance,← Real.le_log_iff_exp_le (by positivity),log_div (by positivity)
    (by norm_num),log_div (by norm_num) (by positivity),log_pow,log_one]
  push_cast
  have hh : 1000 * log d ≤ log d ^ 3 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (h.trans
      (le_self_pow₀ (by linarith) (by decide))) (by linarith)
  linarith only [h,hh,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

end LinearArboricity.Fragments
