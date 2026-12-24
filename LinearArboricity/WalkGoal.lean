import LinearArboricity.SplitGoal
import LinearArboricity.ErrorRows
import LinearArboricity.WalkMargin

/-! The second experiment controls the errors after the walk even
conditional on the first experiment and the choice of transferred edges. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Body

universe u

variable {V J : Type u} [Fintype V] [Fintype J] {F : SimpleGraph V} {h : V → ℝ}
    {S : V → Finset J} {D K : ℕ} {a b : ℝ} {x : V}

omit [Fintype J] in
theorem ErrorRows.goal (g : Transfer.Large K D) (a : ErrorRows F h S D) (α : ℝ) :
    Goal (log D) α (fun u => ∀ x, |act (steps (walk F h) (time D))
      (initialError S h α u) x| ≤ 1 / Transfer.scale D^4) (Transfer.limit D) := by
  refine ⟨V,inferInstance,region F S (time D),coeff F h S (time D),
    fun _ => 1 / Transfer.scale D^4,?_,?_,?_,?_⟩
  · intro x
    exact walk_margin g (fun j _ => (a.small g x j).1) (fun j _ => (a.small g x j).2) (a.sum x)
  · intro x
    exact ((Nat.cast_le.mpr (a.read (time D) x)).trans (support_scale g)).trans (limit_row g)
  · intro j
    exact (Nat.cast_le.mpr (a.overlap (time D) j)).trans (overlap_scale g)
  · intro u hu x
    rw [← smooth]
    exact hu x

omit [Fintype J] in
theorem ErrorRows.reduce (a : ErrorRows F h S D) {H : SimpleGraph V} (hs : H ≤ F) :
    ErrorRows H h S D := by
  obtain ⟨f,hm⟩ := a.flex.reduce hs
  exact ⟨f,fun x y => (steps_mono f.chain.nonneg hm _ x y).trans (a.spread x y),
    fun x => (degree_le_of_le hs).trans (a.degree x),a.size,a.pairs⟩

end LinearArboricity.Splitting
