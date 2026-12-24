import LinearArboricity.PaymentEdges
import LinearArboricity.DenseForest

/-! A connected component of a graph of maximum degree two has
either two vacant ends or none. The two ends at an isolated vertex
are distinct even though both project to that same vertex. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting Cycles Cycles.StageRanks Cut Cut.Draw Cut.Join

universe u

variable {V : Type u} [Fintype V] {k : ℕ}

namespace Ends

abbrev Tip (F : Fin k → SimpleGraph V) :=
  Σ j v, Fin (2 - (F j).degree v)

variable {F : Fin k → SimpleGraph V}

def mates (F : Fin k → SimpleGraph V) : SimpleGraph (Tip F) where
  Adj x y := x ≠ y ∧ x.1 = y.1 ∧ (F x.1).Reachable x.2.1 y.2.1
  symm x y h := ⟨h.1.symm,h.2.1.symm,(congrArg (fun j => (F j).Reachable y.2.1 x.2.1) h.2.1).mp h.2.2.symm⟩
  loopless _ h := h.1 rfl

noncomputable def here (F : Fin k → SimpleGraph V) (x : Tip F) :=
  univ.filter fun y : Tip F => x.1 = y.1 ∧ (F x.1).Reachable x.2.1 y.2.1

lemma self (x : Tip F) : x ∈ here F x := mem_filter.mpr ⟨mem_univ _,rfl,Reachable.rfl⟩

lemma here_card (x : Tip F) :
    (here F x).card = ∑ v : ↥((F x.1).connectedComponentMk x.2.1),
      (2 - (F x.1).degree v) := by
  let c := (F x.1).connectedComponentMk x.2.1
  let Y := Σ v : ↥c, Fin (2 - (F x.1).degree v)
  have he : Fintype.card Y = ∑ v : ↥c, (2 - (F x.1).degree v) := by
    simp [Y,Fintype.card_sigma]
  rw [← he,← card_univ]
  symm
  refine card_bij (fun y _ => (⟨x.1,y.1.val,y.2⟩ : Tip F)) (fun y _ =>
    mem_filter.mpr ⟨mem_univ _,rfl,c.reachable_of_mem_supp (show x.2.1 ∈ c.supp from rfl)
      y.1.property⟩) ?_ ?_
  · rintro ⟨v,a⟩ _ ⟨w,b⟩ _ h
    obtain rfl : v = w := Subtype.ext (congrArg (fun y : Tip F => y.2.1) h)
    have he : a = b := by simpa using h
    subst b
    rfl
  · rintro ⟨j,v,b⟩ h
    have hj : x.1 = j := (mem_filter.mp h).2.1
    have hr := (mem_filter.mp h).2.2
    subst j
    exact ⟨⟨⟨v,ConnectedComponent.sound hr.symm⟩,b⟩,mem_univ _,rfl⟩

lemma deficit (H : SimpleGraph V) (h : ∀ v, H.degree v ≤ 2) (c : H.ConnectedComponent) :
    (∑ v : ↥c, (2 - H.degree v)) = 0 ∨ (∑ v : ↥c, (2 - H.degree v)) = 2 := by
  have he := c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at he
  have hs : ∑ v : ↥c, H.degree v = 2 * c.toSimpleGraph.edgeFinset.card := by
    simp_rw [← Dense.degree_component c]
    exact c.toSimpleGraph.sum_degrees_eq_twice_card_edges
  rw [sum_tsub_distrib univ (fun (v : ↥c) _ => h v), hs, sum_const, card_univ, smul_eq_mul]
  omega

lemma degree (h : ∀ j v, (F j).degree v ≤ 2) (x : Tip F) : (mates F).degree x = 1 := by
  have he : (mates F).neighborFinset x = (here F x).erase x := by
    ext y
    simp [mates,here,ne_comm]
  have hc : (here F x).card = 2 := by
    have hh := deficit (F x.1) (h x.1) ((F x.1).connectedComponentMk x.2.1)
    rw [← here_card x] at hh
    exact hh.resolve_left (card_pos.mpr ⟨x,self x⟩).ne'
  rw [← card_neighborFinset_eq_degree,he,card_erase_of_mem (self x),hc]

end Ends
end LinearArboricity.Payment
