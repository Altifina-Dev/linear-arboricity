import LinearArboricity.ChoiceRank

/-!
# Why the rank restriction in §6.2 precludes cycles

Assign heights 2i and 2i+1 to the first and last end of a path of rank i.
At any vertex, all edges to lower vertices belong to the same matching.
-/

open scoped Classical
open Finset SimpleGraph

namespace LinearArboricity.Cycles

universe u

variable {V : Type u} {n : ℕ} {M B G : SimpleGraph V} {A : Fin n → SimpleGraph V}

theorem acyclic_of_height (r : V → ℕ)
    (h : ∀ x y z, G.Adj x y → G.Adj x z → r y ≤ r x → r z ≤ r x → y = z) :
    G.IsAcyclic := by
  intro v c hc
  obtain ⟨x, hx, hr⟩ := exists_max_image c.support.toFinset r
    ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  have hx' := List.mem_toFinset.mp hx
  let q := c.rotate hx'
  have hq : q.IsCycle := hc.rotate hx'
  have he (y) (hy : y ∈ q.support) : r y ≤ r x := by
    rcases (q.mem_support_iff).mp hy with rfl | hy
    · exact le_rfl
    · exact hr y (List.mem_toFinset.mpr
        (c.mem_support_iff.mpr (.inr ((c.support_rotate hx').perm.mem_iff.mp hy))))
  exact hq.snd_ne_penultimate (h x q.snd q.penultimate (q.adj_snd hq.not_nil)
    (q.adj_penultimate hq.not_nil).symm (he _ (q.getVert_mem_support _))
    (he _ (q.getVert_mem_support _)))

/-- Edges of a fixed matching start at even heights. Retained choices start
at odd heights. Every edge goes from one height to the next. -/
def Ascends (r : V → ℕ) (p : ℕ) (x y : V) : Prop :=
  r x % 2 = p ∧ r y = r x + 1 ∨ r y % 2 = p ∧ r x = r y + 1

structure Ranked (M : SimpleGraph V) (A : Fin n → SimpleGraph V) (r : V → ℕ) : Prop where
  fixed : ∀ x y, M.Adj x y → Ascends r 0 x y
  links : ∀ j x y, (A j).Adj x y → Ascends r 1 x y

variable [Fintype V] {r : V → ℕ}

noncomputable local instance (priority := 2500) heightDec (L : SimpleGraph V) :
    DecidableRel L.Adj := fun _ _ ↦ Classical.propDecidable _

private theorem matching_unique (h : ∀ x, G.degree x ≤ 1)
    {x y z : V} (hy : G.Adj x y) (hz : G.Adj x z) : y = z :=
  card_le_one_iff.mp (show (G.neighborFinset x).card ≤ 1 from h x)
    ((G.mem_neighborFinset _ _).mpr hy) ((G.mem_neighborFinset _ _).mpr hz)

theorem Ranked.linear (a : Ranked M A r) (hm : ∀ x, M.degree x ≤ 1)
    (hb : ∀ x, B.degree x ≤ 1) (hl : ∀ x y, B.Adj x y → ∃ j, (A j).Adj x y) :
    IsLinearForest (M ⊔ B) := by
  constructor
  · apply acyclic_of_height r
    intro x y z hy hz hxy hxz
    rcases (sup_adj _ _ _ _).mp hy with hy | hy <;>
      rcases (sup_adj _ _ _ _).mp hz with hz | hz
    · exact matching_unique hm hy hz
    · obtain ⟨j, hj⟩ := hl x z hz
      have h := a.fixed x y hy
      have h' := a.links j x z hj
      unfold Ascends at h h'
      omega
    · obtain ⟨j, hj⟩ := hl x y hy
      have h := a.fixed x z hz
      have h' := a.links j x y hj
      unfold Ascends at h h'
      omega
    · exact matching_unique hb hy hz
  · intro x
    have he : (M ⊔ B).neighborFinset x = M.neighborFinset x ∪ B.neighborFinset x := by
      ext z
      simp [sup_adj]
    rw [← card_neighborFinset_eq_degree, he]
    exact (card_union_le _ _).trans (Nat.add_le_add (hm x) (hb x))

end LinearArboricity.Cycles
