import LinearArboricity.WaitingTrialFirst

/-! A real-only component is a minimal nonempty set of trial parts
closed along real edges and having no unfilled slots. Intersections
of two such closed sets are closed. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Transfer Sequence Directions Free.Slots Links

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {T : Finset V}
    {p : V → V → Bool} {C D : Finset (V × Bool)} {v u : V}

noncomputable def slot (T : Finset V) (p : V → V → Bool) (v u : V) :=
  (v,if v ∈ T then p v u else false)

noncomputable def required (T : Finset V) (v : V) : ℕ := if v ∈ T then 2 else 4

noncomputable def usedAt (G : SimpleGraph V) (T : Finset V) (p : V → V → Bool)
    (a : V × Bool) :=
  (G.neighborFinset a.1).filter (fun u => slot T p a.1 u = a)

def Fits (G : SimpleGraph V) (T : Finset V) (p : V → V → Bool) :=
  ∀ a, (usedAt G T p a).card ≤ required T a.1

structure Saturated (G : SimpleGraph V) (T : Finset V) (p : V → V → Bool)
    (C : Finset (V × Bool)) : Prop where
  closed : ∀ v u, G.Adj v u → (slot T p v u ∈ C ↔ slot T p u v ∈ C)
  filled : ∀ a ∈ C, (usedAt G T p a).card = required T a.1

structure Minimal (G : SimpleGraph V) (T : Finset V) (p : V → V → Bool)
    (C : Finset (V × Bool)) : Prop extends Saturated G T p C where
  nonempty : C.Nonempty
  minimal : ∀ D ⊆ C, Saturated G T p D → D.Nonempty → C ⊆ D

lemma Saturated.minimal_part (h : Saturated G T p C) (hc : C.Nonempty) :
    ∃ D ⊆ C, Minimal G T p D := by
  let F := C.powerset.filter fun D => Saturated G T p D ∧ D.Nonempty
  have he : C ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h,hc⟩
  obtain ⟨D,hD,hm⟩ := exists_min_image F Finset.card ⟨C,he⟩
  obtain ⟨hs,hd,hn⟩ := mem_filter.mp hD
  have hs := mem_powerset.mp hs
  refine ⟨D,hs,hd,hn,?_⟩
  intro E he hh hn
  have ht := hm E (mem_filter.mpr ⟨mem_powerset.mpr (he.trans hs),hh,hn⟩)
  exact (eq_of_subset_of_card_le he ht).ge

lemma Minimal.unique (h : Minimal G T p C) (h' : Minimal G T p D)
    {a} (ha : a ∈ C) (ha' : a ∈ D) : C = D := by
  have hs : Saturated G T p (C ∩ D) := by
    refine ⟨fun v u hu => ?_,fun _ ha => h.filled _ (mem_inter.mp ha).1⟩
    rw [mem_inter,mem_inter,h.closed _ _ hu,h'.closed _ _ hu]
  have hn : (C ∩ D).Nonempty := ⟨a,mem_inter.mpr ⟨ha,ha'⟩⟩
  exact Subset.antisymm ((h.minimal _ inter_subset_left hs hn).trans inter_subset_right)
    ((h'.minimal _ inter_subset_right hs hn).trans inter_subset_left)

noncomputable def sector (G : SimpleGraph V) (T : Finset V) (p : V → V → Bool)
    (C : Finset (V × Bool)) : SimpleGraph V where
  Adj v u := G.Adj v u ∧ slot T p v u ∈ C ∧ slot T p u v ∈ C
  symm := fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless := fun _ h => h.1.ne rfl

omit [Fintype V] in
lemma sector_le : sector G T p C ≤ G := fun _ _ h => h.1

lemma Saturated.lower (h : Saturated G T p C) {a} (ha : a ∈ C) :
    required T a.1 ≤ (sector G T p C).degree a.1 := by
  rw [← h.filled a ha,← card_neighborFinset_eq_degree]
  apply card_le_card
  intro u hu
  obtain ⟨hu,he⟩ := mem_filter.mp hu
  have hu := (mem_neighborFinset _ _ _).mp hu
  rw [mem_neighborFinset]
  exact ⟨hu,by rwa [he],(h.closed _ _ hu).mp (by rwa [he])⟩

lemma Minimal.core (h : Minimal G T p C) : Core (sector G T p C) := by
  intro x y he
  refine le_trans ?_ (h.toSaturated.lower he.2.2)
  unfold required
  split <;> decide

lemma Minimal.branches (h : Minimal G T p C) : Branches (sector G T p C) T := by
  intro x y he hy
  refine le_trans ?_ (h.toSaturated.lower he.2.2)
  change 3 ≤ required T y
  simp [required,hy]

lemma Minimal.adj (h : Minimal G T p C) : ∃ x y, (sector G T p C).Adj x y := by
  obtain ⟨a,ha⟩ := h.nonempty
  have hp : 0 < (sector G T p C).degree a.1 := lt_of_lt_of_le
    (by unfold required; split <;> decide) (h.toSaturated.lower ha)
  rw [← card_neighborFinset_eq_degree] at hp
  obtain ⟨u,hu⟩ := card_pos.mp hp
  exact ⟨a.1,u,(mem_neighborFinset _ _ _).mp hu⟩

end LinearArboricity.Terminal.Project
