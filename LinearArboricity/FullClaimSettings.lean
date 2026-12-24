import LinearArboricity.CutTransferDirectedHamilton

/-! Claim on the settings in §11.1. Retain the selected settings
and the exact arc set in the conclusion of the routing argument. -/

open Finset Equiv
open scoped Classical

namespace LinearArboricity.Cut.Router.Kit

variable {U : Type*} {E : U → U → Prop} {ζ : ℝ} {T : Zone ζ → Finset U} {k : ℕ}
    (d : Kit E T k) [Fintype U] {A B : Finset (U × U)} {S : Finset U}
    {p : Perm (Fin (k+1))}

theorem settings (ha : Passage E S d.source d.dest A)
    (hA : A.card + Fintype.card d.Idx ≤ S.card)
    (hb : Passage E Sᶜ (fun i ↦ d.stop i) (fun i ↦ d.start (p i)) B)
    (hB : B.card ≤ Sᶜ.card + Fintype.card (Fin (k+1))) :
    ∃ (s : Fin k → Bool) (q : Perm U), (∀ x, E x (q x)) ∧
      (∀ x y, ∃ n : ℕ, (q^n) x = y) ∧
      A ∪ B ∪ d.matching s = univ.image fun x => (x,q x) := by
  obtain ⟨s,hs⟩ := d.route p
  let M := A ∪ B ∪ d.matching s
  have h₁ : A ⊆ M := subset_union_left.trans subset_union_left
  have h₂ : B ⊆ M := subset_union_right.trans subset_union_left
  have h₃ : d.matching s ⊆ M := subset_union_right
  have ho (j : d.Idx) : ∃ v, (d.dest j,v) ∈ M := by
    unfold dest
    rcases wire d.two j with i | ⟨i,u⟩
    · obtain ⟨v,hv⟩ := hb.start i
      exact ⟨v,h₂ hv⟩
    · exact ⟨_,h₃ (d.mate_mem s i u)⟩
  have hi (j : d.Idx) : ∃ v, (v,d.source j) ∈ M := by
    rcases j with i | ⟨i,u⟩
    · obtain ⟨j,rfl⟩ := p.surjective i
      obtain ⟨v,hv⟩ := hb.finish j
      exact ⟨v,h₂ hv⟩
    · obtain ⟨v,hv⟩ := d.mate_in s i u
      exact ⟨v,h₃ hv⟩
  have hm' : M.card ≤ Fintype.card U := by
    have hh := d.match_bound s
    have hc := card_union_le A B
    have hm : M.card ≤ (A ∪ B).card + (d.matching s).card := card_union_le _ _
    have hs' := card_le_univ S
    rw [card_compl] at hB
    omega
  suffices hh : Hamilton (fun x y => E x y ∧ (x,y) ∈ M) by
    obtain ⟨q,hq,hc⟩ := hh
    refine ⟨s,q,fun x => (hq x).1,hc,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
    · intro e he
      obtain ⟨x,_,rfl⟩ := mem_image.mp he
      exact (hq x).2
    · rw [card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1),card_univ]
      exact hm'
  refine hamilton_of_arcs (A := M) hm' ?_ ?_ ?_ ?_
  · intro x y hxy
    refine ⟨?_,hxy⟩
    rcases mem_union.mp hxy with hh | hh
    · exact (mem_union.mp hh).elim (ha.respects x y) (hb.respects x y)
    · exact d.match_edges s x y hh
  · intro x
    by_cases hx : x ∈ S
    · rcases ha.out x hx with ⟨i,rfl⟩ | ⟨v,hv⟩
      · exact ho i
      · exact ⟨v,h₁ hv⟩
    · rcases hb.out x (mem_compl.mpr hx) with ⟨i,rfl⟩ | ⟨v,hv⟩
      · obtain ⟨v,hv⟩ := ha.start (.inl (p i))
        exact ⟨v,h₁ hv⟩
      · exact ⟨v,h₂ hv⟩
  · intro x
    by_cases hx : x ∈ S
    · rcases ha.into x hx with ⟨i,rfl⟩ | ⟨v,hv⟩
      · exact hi i
      · exact ⟨v,h₁ hv⟩
    · rcases hb.into x (mem_compl.mpr hx) with ⟨i,rfl⟩ | ⟨v,hv⟩
      · obtain ⟨j,hj⟩ := wire_onto d.two (.inl i)
        obtain ⟨v,hv⟩ := ha.finish j
        rw [dest,hj] at hv
        exact ⟨v,h₁ hv⟩
      · exact ⟨v,h₂ hv⟩
  · intro f hf
    have hfa : Constant A f := fun _ _ he ↦ hf _ _ (h₁ he)
    have hfb : Constant B f := fun _ _ he ↦ hf _ _ (h₂ he)
    have hc := hs f (ha.equal f hfa) (fun i j ↦ hf _ _ (h₃ (d.mate_mem s i j)))
      (hb.equal f hfb)
    have hh (u : U) : f u = f (d.start 0) := by
      by_cases hu : u ∈ S
      · obtain ⟨i,hi⟩ := ha.cover f hfa u hu
        exact hi.trans (hc i)
      · obtain ⟨i,hi⟩ := hb.cover f hfb u (mem_compl.mpr hu)
        exact hi.trans ((hb.equal f hfb i).trans (hc (.inl (p i))))
    exact fun x y ↦ (hh x).trans (hh y).symm

end LinearArboricity.Cut.Router.Kit
