import LinearArboricity.SupportScale
import LinearArboricity.Reach
import LinearArboricity.BlockedMass

/-! Simultaneous weight functions for all copies at this level. We
only need to test rows that still have at least half their mass. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Diffusion

universe u

variable {V : Type u} [Fintype V] {F H : SimpleGraph V} {h z d u : V → ℝ}
    {α : ℝ} {m n : ℕ}

variable {W : Type*} {P : Finset (Sym2 W)}
    {U : Finset V} {K D : ℕ} {L : V → V → Option ↥P}

abbrev Heavy (F : SimpleGraph V) (h : V → ℝ) (D : ℕ) :=
  {x : V // 1/2 ≤ ∑ y, steps (walk F h) (time D+1) x y}

noncomputable def tests (F : SimpleGraph V) (h : V → ℝ) (D : ℕ)
    (L : V → V → Option ↥P) (x : Heavy F h D) :=
  charge (walk F h) (time D) x.val L

structure Before (F : SimpleGraph V) (h : V → ℝ) (D : ℕ) (U : Finset V)
    (L : V → V → Option ↥P) : Prop where
  flex : Flexible F h
  degree : ∀ x, F.degree x ≤ D
  labeled : ∀ z ∉ U, ∀ y ∉ U, walk F h z y ≠ 0 → ∃ j, L z y = some j
  blocked : ∀ z, ∑ y ∈ U, walk F h z y ≤ 1/16
  positive : 0 < time D
  ends_le : ∀ e, (ends L e).card ≤ 2
  labels_le : ∀ z, (labels L z).card ≤ D
  spread : ∀ x y, steps (walk F h) (time D) x y ≤ 1 / (D : ℝ)^(20*Transfer.r0)

theorem Before.valid (a : Before F h D U L) (g : Transfer.Large K D) :
    Transfer.Tests P (tests F h D L) D := by
  have c := a.flex.chain
  refine ⟨fun x => ⟨charge_pos c _ _ _,
    fun e => (point_charge c e (a.ends_le e) (by positivity)
      (a.spread x.val)).trans (scale_small g),
    clean_mass c a.labeled a.blocked a.positive x.property,charge_le c L _ _ _⟩,?_,?_⟩
  · intro x
    exact (Nat.cast_le.mpr (support_le (h := h) a.degree a.labels_le (time D) x.val)).trans
      (support_scale g)
  · intro e
    apply le_trans _ (overlap_scale g)
    apply Nat.cast_le.mpr
    apply le_trans _ (overlap_le (h := h) a.degree (a.ends_le e) (time D))
    exact card_le_card_of_injOn Subtype.val
      (fun _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
      (fun _ _ _ _ he => Subtype.ext he)

end LinearArboricity.Diffusion
