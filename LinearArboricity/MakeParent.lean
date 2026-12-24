import LinearArboricity.Sigma

/-! The length cutoff causes no dependence on the order of the graph.
The same numerical bound covers the shorter cutoff in the remainder. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential Scale

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {E : Finset (Sym2 V)}
    {D K j g : ℕ} {a α k m : ℝ}

theorem short_cap (h : Pool.Large D) (hg : g ≤ girth D) :
    ((excess D * g + 1 : ℕ) : ℝ) ≤ exp (log D ^ 2) := by
  have hp := h.regular.pos
  have hd := h.regular.dpos
  have hl := h.sizes.log_degree.le
  have he : (excess D : ℝ) ≤ 2 * L2 D := by
    have hh := Nat.ceil_lt_add_one (pow_nonneg (zero_le_one.trans hl) 75)
    have ha := pow_le_pow_right₀ hl (show 75 ≤ 5000 by decide)
    unfold excess
    linarith only [hh,ha,h.sizes.log_le,h.regular.one]
  have hw : (g : ℝ) ≤ 2 * L2 D ^ 1000 := by
    apply le_trans (Nat.cast_le.mpr hg)
    unfold girth
    linarith only [Nat.ceil_lt_add_one (pow_nonneg hp.le 1000),
      one_le_pow₀ h.regular.one (n := 1000)]
  have h2 : L2 D ^ 1002 ≤ D := by
    apply le_trans _ h.sizes.last
    have ht : L2 D ≤ Scale.E 4 D :=
      exp_le_exp.mpr (pow_le_pow_right₀ h.sizes.base_one (by decide : 2 ≤ 4))
    exact (pow_le_pow_right₀ h.regular.one (show 1002 ≤ 2*5000 by decide)).trans
      (pow_le_pow_left₀ hp.le ht _)
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  apply le_trans _ ((show (D : ℝ) ≤ exp (log D ^ 2) by
    rw [← log_le_iff_le_exp hd]
    nlinarith only [hl]))
  apply le_trans _ h2
  have hh := mul_le_mul he hw (Nat.cast_nonneg _) (by positivity)
  have hc := mul_le_mul_of_nonneg_right h.regular.scale (pow_nonneg hp.le 1001)
  linarith only [hh,hc,one_le_pow₀ h.regular.one (n := 1001)]

theorem share_min (hl : 1/4 ≤ α) (hu : α ≤ 3/4) (i : Bool) :
    1/4 ≤ share α i := by
  cases i
  · change 1/4 ≤ 1 - α
    linarith
  · exact hl

theorem make_parent (h : Pool.Large D) (hd : Transfer.Large K D) (hg : g ≤ girth D)
    (hm : 0 < m) (hk : 0 < k) (hl : 1/4 ≤ α) (hu : α ≤ 3/4)
    (hp : ∀ y, phi G y (excess D) g E (sigma D j m k) ≤ beta D j) :
    Parent G E (excess D) g (log D) α (chance D) (beta D j) (sigma D j m k)
      (fun i => sigma D (j+1) m (share α i * k)) := by
  refine ⟨by linarith only [hd.log],short_cap h hg,(chance_bounds hd).1,
    (chance_bounds hd).2,by linarith,by linarith,exp_pos _,?_,hp,
    fun i => sigma_step D j hm hk (share_min hl hu i)⟩
  exact fun i => sigma_pos D (j+1) hm (mul_pos (by linarith [share_min hl hu i]) hk)

end LinearArboricity.Splitting
