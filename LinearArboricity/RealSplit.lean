import LinearArboricity.ExactSums
import LinearArboricity.FlexLower

/-! Composition of both experiments, including the exact values on
flexible edges and stubs, conditional on the incidence data of the level. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential

universe u

variable {V C I : Type u} [Fintype V] [Fintype C] [Fintype I] {G : SimpleGraph V}
    {α σ b : ℝ} {τ : Bool → ℝ} {D K s g : ℕ} {S T : C → Finset (Sym2 V)}
    {n : C → ℝ} {R : I → Finset (Sym2 V)} {E P : Finset (Sym2 V)}
    {F : SimpleGraph C} {U : Finset C} {L : C → C → Option ↥P}
    {z : Sym2 V → Bool}

theorem Parent.select (p : Parent G E s g (log D) α (chance D) b σ τ)
    (a : Data D n S T R) (d : Transfer.Large K D) :
    ∃ z, First G E s g (log D) α b τ z ∧ Ordinary D n S T R (chance D) z := by
  apply p.start (a.goal d _)
  exact (le_add_of_nonneg_right (exp_pos _).le).trans (capacity d)

theorem Parent.complete (p : Parent G E s g (log D) α (chance D) b σ τ)
    (a : Data D n S T R) (d : Transfer.Large K D)
    (lo : 1/4 ≤ α) (hi : α ≤ 3/4)
    (hz : First G E s g (log D) α b τ z) (ho : Ordinary D n S T R (chance D) z)
    (hf : Before F (flex n S z) D U L) (B : Finset ↥P)
    (loss : ∀ x, ∑ y, steps (walk (after F L B) (flex n S z)) (time D+1) x y ≤
       1-1/Transfer.scale D^3) :
    ∃ (u : Sym2 V → Bool) (w : C → ℝ),
      Second G E (B.image Subtype.val) s g (log D) b τ z u ∧
      Ordinary D n (assigned S z) (assigned T z) (assigned R z) α u ∧
      Correct (after F L B) n (flex n S z)
        (fun y => hits (assigned S z y) u true) α w := by
  have he := (a.errors z hf).reduce (after_sub F L B)
  have hc := ((a.assigned_data z).goal d α).and (he.goal d α)
  obtain ⟨u,hu,hu',hw⟩ := p.finish hc (capacity d) hz (B.image Subtype.val)
  have hsum (y) : flex n S z y + (assigned S z y).card = n y := sub_add_cancel _ _
  obtain ⟨w,hh⟩ := exact_sums d he.flex lo hi hsum (flex_lower d a.real ho)
    hu'.1.1 hw loss
  exact ⟨u,w,hu,hu',hh⟩

end LinearArboricity.Splitting
