import LinearArboricity.CutTransferPortScale
import LinearArboricity.CutTransferAdjust
import LinearArboricity.CutTransferLoss

/-! The cut ratio on ports after the edges used for payments are removed. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cut

open Body Scale

variable {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y]
    {L : Side U X} {R : Side V Y} {W D : U → V → ℝ} {μ γ ε : ℝ}

omit [Fintype U] [Fintype V] in
theorem Expands.weaken (a : Expands W L R γ) (h : μ ≤ γ) : Expands W L R μ := by
  intro T S
  exact le_trans (mul_le_mul_of_nonneg_right h (le_min
    (add_nonneg (total_nonneg _ _) (total_nonneg _ _))
    (add_nonneg (total_nonneg _ _) (total_nonneg _ _)))) (a T S)

omit [Fintype U] [Fintype V] in
theorem Balanced.weaken (a : Balanced W L R ε) (h : ε ≤ μ) : Balanced W L R μ := by
  constructor
  · intro x
    obtain ⟨hl, hr⟩ := a.left x
    exact ⟨by linarith, by linarith⟩
  · intro y
    obtain ⟨hl, hr⟩ := a.right y
    exact ⟨by linarith, by linarith⟩

structure Unpaid (W D : U → V → ℝ) : Prop where
  nonneg : ∀ u v, 0 ≤ D u v
  sub : ∀ u v, D u v ≤ W u v
  left : ∀ u, (univ.filter fun v ↦ D u v ≠ W u v).card ≤ 1
  right : ∀ v, (univ.filter fun u ↦ D u v ≠ W u v).card ≤ 1

variable {J Q : SimpleGraph V} {A B : Finset V} {d : ℕ} {t : ℝ}

noncomputable def testRange (J : SimpleGraph V) (d : ℕ) (t : ℝ) :=
  ⌈(2/tau d) * (verts J).card / √t⌉₊

def PortSide (J : SimpleGraph V) (d : ℕ) (t : ℝ) {A : Finset V}
    (Z : Side A X) (h : ∀ v ∈ A, 0 < share d J v) (W : A → U → ℝ) :=
  (∀ a, grouped Z univ a ≤ 2/tau d) ∧
  DegreeControl W Z (1/L3 d ^ 18) ∧
  Adjustment W (panel A (share d J) h) Z (L3 d ^ 9) t (testRange J d t) (1/L3 d ^ 30)

theorem port_ratio (start : PoolStart J Q A B d t)
    (g : Growth 3000 d) (hd : Ready d) (ht : L4 d ≤ t) (hb : Bounded J d)
    (ha : A ⊆ verts J) (hb' : B ⊆ verts J)
    {Z : Side A X} {Z' : Side B Y} {D : A → B → ℝ}
    (zl : PortSide J d t Z start.left (array Q A B (share d J) t))
    (zr : PortSide J d t Z' start.right (transpose (array Q A B (share d J) t)))
    (del : Unpaid (array Q A B (share d J) t) D) :
    Balanced D Z Z' (2/L3 d ^ 18) ∧ Expands D Z Z' (1/L2 d ^ 2100 / 200) := by
  have sc := port_scale g hd ht
  have ht' := start.bounds.time
  have h₂ := hd.pos
  have h₃ : 2 ≤ L3 d := (g.one 3).trans (Nat.le_ceil _)
  have hl : 1 ≤ L3 d := by linarith only [h₃]
  have hp := zero_lt_one.trans_le hl
  have hτ : 0 < tau d := one_div_pos.mpr (pow_pos hp _)
  have hsmall : 1/L2 d ^ 2100 / 2 ≤ 1 := by
    have hh := one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hd.one (n := 2100))
    linarith only [hh]
  have hr : Cut.total (panel B (share d J) start.right) univ ≤ testRange J d t * √t := by
    refine range_of_grouped (N := (verts J).card) (M := 2/tau d)
      (panel B (share d J) start.right) ht' ?_ (by positivity) ?_
    · rw [Fintype.card_coe]
      exact Nat.cast_le.mpr (card_le_card hb')
    intro v
    rw [panel_grouped]
    have hv : share d J v ≤ 1 := by
      rw [share, div_le_iff₀ hd.denom, one_mul, le_sub_iff_add_le]
      exact_mod_cast (show J.degree v + 1 ≤ d from hb v)
    have hτ' : tau d ≤ 1 := by rw [tau, div_le_one (by positivity)]; exact one_le_pow₀ hl
    exact hv.trans ((le_div_iff₀ hτ).mpr (by linarith only [hτ']))
  have hl' : Cut.total Z univ ≤ testRange J d t * √t :=
    range_of_grouped (N := (verts J).card) (M := 2/tau d) Z ht'
      (by rw [Fintype.card_coe]; exact Nat.cast_le.mpr (card_le_card ha)) (by positivity) zl.1
  obtain ⟨hc, he⟩ := reweight start.bounds start.dual (fun u ↦ ⟨u, rfl⟩) (fun u ↦ ⟨u, rfl⟩)
    hr hl' start.close sc.old (by positivity) (by positivity) (by positivity) hsmall sc.small
    zl.2.2 zr.2.2 zl.2.1 zr.2.1 start.ratio
  have hrm := loss_sparse Z start.bounds.entries del.nonneg
    (by positivity) (by positivity) zr.1 del.left
  have hlm := loss_sparse Z' start.dual.entries (D := transpose D) (fun v u ↦ del.nonneg u v)
    (by positivity) (by positivity) zl.1 del.right
  refine ⟨?_, (he.remove del.sub hrm hlm).weaken sc.ratio⟩
  have hnew : Balanced D Z Z' (1/L3 d ^ 18 + L3 d ^ 9 / t * (2/tau d)) :=
    ⟨hrm.close del.sub (by positivity) hc.left, hlm.close (fun v u ↦ del.sub u v)
      (by positivity) hc.right⟩
  exact hnew.weaken (by rw [← mul_one_div 2 (L3 d ^ 18), two_mul]; exact add_le_add le_rfl sc.deletion)

end LinearArboricity.Cut
