import LinearArboricity.WaitingGrowth

/-! Any core covered by short routes to S has small degree excess. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.Directions
open Body

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {s n d L : ℕ} {S : Finset V}

lemma Core.lower (h : Core H) (hsub : H ≤ G) (hg : Girth G L)
    (hd : Near G H S s) (hl : 2*(2*s+n)+2 ≤ L) :
    n * (excess H / 2) ≤ potential G H S (2*s+n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    refine sum_nonneg fun y _ => sum_nonneg fun z hz => Real.log_nonneg ?_
    have he := h.nonempty hsub hg (by omega) hd ((mem_neighborFinset _ _ _).mp hz)
      (show 2*s ≤ 2*s+0 by omega)
    exact_mod_cast (show 1 ≤ (labels G S (2*s+0) y z).card from card_pos.mpr he)
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← Nat.add_assoc]
    exact (add_le_add (ih (by omega)) (le_refl _)).trans (h.growth hsub hg hd (by omega) (by omega))

lemma Core.upper (h : Core H) (hsub : H ≤ G) (hg : Girth G L)
    (hd : Near G H S s) (hl : 2*s+2 ≤ L) (hn : 2*s ≤ n) (hs : S.card ≤ d^3) :
    potential G H S n ≤ volume H * (3 * log d) := by
  unfold volume potential
  rw [sum_mul]
  refine sum_le_sum fun y _ => ?_
  have he (z) (hz : z ∈ H.neighborFinset y) : log (labels G S n y z).card ≤ 3 * log d := by
    have hu := h.nonempty hsub hg hl hd ((mem_neighborFinset _ _ _).mp hz) hn
    have hh := Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr hu))
      (Nat.cast_le.mpr ((card_le_card (filter_subset _ _)).trans hs))
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hh
    exact hh
  refine (sum_le_sum he).trans ?_
  rw [sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree]

lemma Core.directions (h : Core H) (hsub : H ≤ G)
    (hg : ∀ x, ∀ p : G.Walk x x, p.IsCycle → 100 * s * log d < p.length)
    (hd : Near G H S s) (hs : S.card ≤ d^3)
    (hs' : 1 ≤ s) (hd' : 1 ≤ log d) {R : ℝ} (hr : 0 ≤ R)
    (hu : volume H ≤ 2 * s * R) (he : R - 2*S.card ≤ excess H) :
    R ≤ 4*S.card := by
  let n := ⌈32*(s : ℝ)*log d⌉₊
  let L := 2*(2*s+n)+2
  have hp := zero_lt_one.trans_le hd'
  have hs0 : (1 : ℝ) ≤ s := by exact_mod_cast hs'
  have hp' := zero_lt_one.trans_le hs0
  have hh : (L : ℝ) ≤ 100 * s * log d := by
    unfold L n
    push_cast
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 32*(s : ℝ)*log d),
      mul_le_mul_of_nonneg_left hd' hp'.le,hs0]
  have hg' : Girth G L := by
    intro x p hc
    exact_mod_cast lt_of_le_of_lt hh (hg x p hc)
  have hl := h.lower hsub hg' hd (show 2*(2*s+n)+2 ≤ L from le_rfl)
  have h1 := hl.trans (h.upper hsub hg' hd (by unfold L; omega) (by omega) hs)
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hu (by positivity))
  by_contra! hbad
  have h3 : R/2 < excess H := by linarith only [he,hbad]
  have hn : 32*(s : ℝ)*log d ≤ n := Nat.le_ceil _
  have hn' := mul_le_mul_of_nonneg_right hn (show 0 ≤ excess H by linarith only [h3,hr])
  linarith only [h2, hn', mul_lt_mul_of_pos_right h3 (mul_pos hp' hp),
    mul_nonneg (mul_pos hp' hp).le hr]

end LinearArboricity.Terminal.Directions
