import LinearArboricity.InitialPotential

/-! Scale comparisons for the main case. The radius used in counting
witnesses is much larger than the one used in the copy graph. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Potential

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {U : Finset V}
    {x : V} {D : ℝ} {w : V → V → ℝ} {m s k g : ℕ}

open Real Scale

noncomputable def girth (d : ℕ) := ⌈L2 d ^ 1000⌉₊
noncomputable def excess (d : ℕ) := ⌈(log d)^75⌉₊

variable {d : ℕ}

theorem size (h : Growth 33 d) (hr : Body.Ready d) :
    (d+1)^(2 * girth d) ≤ Body.n0 d := by
  have hd := hr.dpos
  have hd' : 2 ≤ d := by exact_mod_cast (show 1 < (d : ℝ) from h.degree)
  have he : d+1 ≤ d^2 := by nlinarith
  refine le_trans (Nat.pow_le_pow_left he _) ?_
  rw [← pow_mul]
  have hx : (girth d : ℝ) ≤ 2 * L2 d ^ 1000 := by
    have hc := Nat.ceil_lt_add_one (pow_nonneg hr.pos.le 1000)
    unfold girth
    linarith only [hc, one_le_pow₀ hr.one (n := 1000)]
  have hs : (↑(d ^ (2 * (2 * girth d))) : ℝ) ≤ exp (L2 d ^ 2000) := by
    rw [Nat.cast_pow,← Real.log_le_iff_le_exp (by positivity),Real.log_pow,
      Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    have hl := lt_trans zero_lt_one h.log_degree
    have hll : log d ≤ L2 d := by
      exact le_trans (by simpa using pow_le_pow_right₀ h.log_degree.le (show 1 ≤ 33 by decide))
        h.log_le
    calc
      _ ≤ 2 * (2 * (2 * L2 d^1000)) * L2 d := by gcongr
      _ = 8 * L2 d^1001 := by rw [show 1001 = 1000+1 by rfl,pow_succ]; ring
      _ ≤ L2 d * L2 d^1001 :=
        mul_le_mul_of_nonneg_right (by linarith only [hr.scale]) (pow_nonneg hr.pos.le _)
      _ ≤ _ := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ hr.one (by decide)
  exact_mod_cast hs.trans (Nat.le_ceil _)

theorem thin_of_sparse (h : Growth 33 d) (hr : Body.Ready d)
    (hs : Body.LocalSparse G d) (hd : ∀ y, G.degree y ≤ d) (x : V) :
    Thin G x (girth d) d (L2 d) := by
  intro X hx hn
  obtain ⟨y,hy,hsmall⟩ := hs X hn ((card_le_card hx).trans
    ((Body.ball_le hd _ _).trans (size h hr)))
  exact ⟨y,hy,hsmall.trans_le (div_le_div_of_nonneg_left hr.dpos.le (pow_pos hr.pos _)
    (pow_le_pow_right₀ hr.one (show 10 ≤ 11 by decide)))⟩

end LinearArboricity.Potential
