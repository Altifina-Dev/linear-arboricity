import LinearArboricity.Demand
import LinearArboricity.Moore

/-! Scheduling the actual pairs in a cost k_sep group. Extra deletions
are allowed before, during and after a prescribed round. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Separation
open Potential

universe u

variable {V : Type u} [Fintype V] {G H F D : SimpleGraph V} {U X S : Finset V}
    {r : V → ℕ} {a : ℝ} {d k g n : ℕ} {x y : V}

noncomputable def pairs (G F : SimpleGraph V) (U X : Finset V) (r : V → ℕ)
    (g : ℕ) (x : V) :=
  if (critical G F U X r g x).card = 2 then critical G F U X r g x else ∅

theorem pair_sub (G F : SimpleGraph V) (U X : Finset V) (r : V → ℕ) (g : ℕ) (x : V) :
    pairs G F U X r g x ⊆ critical G F U X r g x := by
  unfold pairs
  split
  · exact Subset.refl _
  · exact empty_subset _

theorem pair_adj (he : y ∈ pairs G F U X r g x) : G.Adj x y :=
  (mem_neighborFinset _ _ _).mp (mem_filter.mp (pair_sub _ _ _ _ _ _ _ he)).1

theorem pair_conflicts (hc : ∀ v, (critical G F U X r g v).card ≤ 2)
    (ht : ∀ v, G.degree v ≤ 2*k) : Conflicts (pairs G F U X r g) k := by
  refine ⟨fun v => (card_le_card (pair_sub _ _ _ _ _ _ _)).trans (hc v),
    fun _ he => (pair_adj he).ne rfl,?_⟩
  intro v
  apply le_trans _ (ht v)
  apply card_le_card
  intro u hu
  exact (mem_neighborFinset _ _ _).mpr (pair_adj (mem_filter.mp hu).2).symm

theorem critical_mono (h : D ≤ G) (v : V) :
    critical D F U X r g v ⊆ critical G F U X r g v := by
  intro w hw
  obtain ⟨ha,hb⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr
    (h ((mem_neighborFinset _ _ _).mp ha)),hb⟩

def Deals (C : V → Finset V) (f : V → Fin 3) (i : Fin 3) (D : SimpleGraph V) : Prop :=
  ∀ v, f v = i → (D.neighborFinset v ∩ C v).card ≤ 1

theorem separated_of_rounds (hc : ∀ v, (critical G F U X r g v).card ≤ 2) (hs : D ≤ G)
    {f : V → Fin 3} {L : Fin 3 → SimpleGraph V} (hd : ∀ i, D ≤ L i)
    (ht : ∀ i, Deals (pairs G F U X r g) f i (L i)) : Separated D F U X r g := by
  intro v
  by_cases hv : (critical G F U X r g v).card = 2
  · apply le_trans _ (ht (f v) v rfl)
    apply card_le_card
    intro w hw
    refine mem_inter.mpr ⟨?_,?_⟩
    · exact (mem_neighborFinset _ _ _).mpr (hd (f v)
        ((mem_neighborFinset _ _ _).mp (mem_filter.mp hw).1))
    · rw [pairs,if_pos hv]
      exact critical_mono hs v hw
  · exact (card_le_card (critical_mono hs v)).trans (by have := hc v; omega)

end LinearArboricity.Separation
