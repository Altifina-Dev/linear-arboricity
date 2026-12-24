import LinearArboricity.Follows

/-! A single split increases the old blocked proportion by at most
a constant times the inverse square of the logarithm. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential Scale

universe u

variable {V C I : Type u} [Fintype V] [Fintype C] [Fintype I] {G : SimpleGraph V}
    {α σ b : ℝ} {τ : Bool → ℝ} {D K s g : ℕ} {S T : C → Finset (Sym2 V)}
    {n : C → ℝ} {R : I → Finset (Sym2 V)} {E P : Finset (Sym2 V)}
    {z u : Sym2 V → Bool} {i : Bool}

variable (d : Transfer.Large K D) (hl : 1/4 ≤ α) (hu : α ≤ 3/4)
    (hz : Ordinary D n S T R (chance D) z)
    (ht : Ordinary D n (assigned S z) (assigned T z) (assigned R z) α u)

include d hl hu hz ht

omit [Fintype V] [Fintype C] [Fintype I] in
theorem child_out (x : I) (h : Follows E (R x) z u i) :
    (E.card : ℝ) ≤ (share α i + 2/log D^2)*(R x).card + log D^199 := by
  have ha : 0 ≤ share α i := by linarith only [share_min hl hu i]
  have hb := h.bound ha (abs_le.mp (hz.2 x true)).2 (abs_le.mp (ht.2 x i)).2
  have he : ((assigned R z x).card : ℝ) ≤ (R x).card :=
    Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have hc := mul_le_mul_of_nonneg_right (chance_small (by decide : 2 ≤ 499) d)
    (Nat.cast_nonneg (α := ℝ) (R x).card)
  have hn := div_le_div_of_nonneg_right he (by positivity : 0 ≤ 2*log D^2)
  change (E.card : ℝ) ≤ (share α i + chance D)*(R x).card +
    orientMargin (log D) (R x).card + orientMargin (log D) (assigned R z x).card at hb
  unfold orientMargin at hb
  have hh : 2/log D^2 * (R x).card = 1/(2*log D^2) * (R x).card +
      3 * ((R x).card / (2*log D^2)) := by ring
  linarith only [hb,hc,hn,hh,show 0 ≤ ((R x).card : ℝ)/(2*(log D)^2) by positivity]

omit [Fintype V] [Fintype C] [Fintype I] in
theorem child_block (x : C) (h : Follows E (T x) z u i)
    (hs : ((T x).card : ℝ) ≤ n x) :
    (E.card : ℝ) ≤ share α i*(T x).card + n x/log D^2 := by
  have ha : 0 ≤ share α i := by linarith only [share_min hl hu i]
  have hb := h.bound ha (abs_le.mp (hz.1.2 x true)).2 (abs_le.mp (ht.1.2 x i)).2
  have hp := d.pos
  have hc := mul_le_mul (chance_small (by decide : 2 ≤ 499) d) hs
    (Nat.cast_nonneg _) (by positivity)
  have hn : 0 ≤ n x := (Nat.cast_nonneg _).trans hs
  have he : copyMargin (log D) (n x) ≤ n x/(4*log D^2) := by
    apply div_le_div_of_nonneg_left hn (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_right
      (by linarith only [d.log] : 4 ≤ 2*log D) (sq_nonneg _))
    rw [mul_assoc,← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [d.log])
      (by decide)) (by norm_num)
  change (E.card : ℝ) ≤ (share α i + chance D)*(T x).card +
    copyMargin (log D) (n x) + copyMargin (log D) (n x) at hb
  have hh : n x/log D^2 = 1/(2*log D^2)*n x + 2*(n x/(4*log D^2)) := by ring
  linarith only [hb,hc,he,hh]

end LinearArboricity.Splitting
