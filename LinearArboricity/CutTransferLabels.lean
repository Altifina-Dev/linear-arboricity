import LinearArboricity.CutTransferTriples

/-!
Enumerating every eligible edge of every expander once supplies the
labels in the stage matching. The two orientations of an edge are
encoded by one label.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Nibble Sampling LocalLemma Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {V : Type u} [Fintype V] {I C Y : Type*} [Fintype I] [Fintype Y] [Fintype C]
    {M : SimpleGraph V} {R : I → C → Y → Finset V} {i : I} {u v : Y}
    {Q : I → SimpleGraph Y} {n : ℕ} {a : Fin n → I} {l r : Fin n → Y}

structure Lists (Q : I → SimpleGraph Y) (a : Fin n → I) (l r : Fin n → Y) : Prop
    extends Labels a l r where
  adj : ∀ j, (Q (a j)).Adj (l j) (r j)
  full : ∀ i u v, (Q i).Adj u v → ∃ j, a j = i ∧ s(l j,r j) = s(u,v)

theorem labels (Q : I → SimpleGraph Y) :
    ∃ (n : ℕ) (a : Fin n → I) (l r : Fin n → Y), Lists Q a l r := by
  let S := univ.filter (fun z : I × Sym2 Y ↦ z.2 ∈ (Q z.1).edgeSet)
  let n := Fintype.card ↥S
  let e : Fin n ≃ ↥S := (Fintype.equivFin ↥S).symm
  let a (j) := (e j).val.1
  let l (j) := (e j).val.2.out.1
  let r (j) := (e j).val.2.out.2
  have he (j) : s(l j,r j) = (e j).val.2 := (e j).val.2.out_eq
  have ha (j) : (Q (a j)).Adj (l j) (r j) := by
    change s(l j,r j) ∈ (Q (a j)).edgeSet
    rw [he]
    exact (mem_filter.mp (e j).property).2
  refine ⟨n,a,l,r,⟨fun j ↦ (ha j).ne,?_⟩,ha,?_⟩
  · intro j k h h'
    rw [he,he] at h'
    exact e.injective (Subtype.ext (Prod.ext h h'))
  · intro i u v h
    let y : S := ⟨(i,s(u,v)),mem_filter.mpr ⟨mem_univ _,h⟩⟩
    refine ⟨e.symm y,?_,?_⟩
    · simp [a,y]
    · rw [he,e.apply_symm_apply]

noncomputable def incident (a : Fin n → I) (l r : Fin n → Y) (i : I) (u : Y) :=
  univ.filter fun j ↦ a j = i ∧ (l j = u ∨ r j = u)

noncomputable def opposite (l r : Fin n → Y) (u : Y) (j : Fin n) :=
  if l j = u then r j else l j

omit [Fintype I] [Fintype Y] in
lemma at_end {j : Fin n} (hj : j ∈ incident a l r i u) :
    a j = i ∧ s(l j,r j) = s(u,opposite l r u j) := by
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hj
  refine ⟨h₁,?_⟩
  unfold opposite
  split
  · rename_i h
    rw [h]
  · rename_i h
    rw [h₂.resolve_left h,Sym2.eq_swap]

omit [Fintype I] [Fintype Y] in
lemma Lists.inj (h : Lists Q a l r) (i : I) (u : Y) :
    Set.InjOn (opposite l r u) (incident a l r i u) := by
  intro j hj k hk he
  obtain ⟨h₁,h₂⟩ := at_end hj
  obtain ⟨h₃,h₄⟩ := at_end hk
  exact h.unique j k (h₁.trans h₃.symm) (by rw [h₂,h₄,he])

omit [Fintype I] in
lemma Lists.image (h : Lists Q a l r) (i : I) (u : Y) :
    (incident a l r i u).image (opposite l r u) = (Q i).neighborFinset u := by
  ext v
  constructor
  · intro hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    obtain ⟨h₁,h₂⟩ := at_end hj
    rw [mem_neighborFinset]
    change s(u,opposite l r u j) ∈ (Q i).edgeSet
    rw [← h₁,← h₂]
    exact h.adj j
  · intro hv
    obtain ⟨j,h₁,h₂⟩ := h.full i u v ((mem_neighborFinset _ _ _).mp hv)
    rcases Sym2.eq_iff.mp h₂ with hh | hh
    · exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h₁,Or.inl hh.1⟩,
        by simp [opposite,hh.1,hh.2]⟩
    · have he : l j ≠ u := fun h₀ ↦ h.distinct j (h₀.trans hh.2.symm)
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h₁,Or.inr hh.2⟩,
        by rw [opposite,if_neg he,hh.1]⟩

omit [Fintype I] [Fintype C] [Fintype V] [Fintype Y] in
lemma indexed {j : Fin n} (hj : j ∈ incident a l r i u) :
    candidate M R a l r j = pairs M R i u (opposite l r u j) := by
  obtain ⟨h₁,h₂⟩ := at_end hj
  rw [candidate,h₁]
  rcases Sym2.eq_iff.mp h₂ with hh | hh
  · rw [hh.1,hh.2]
  · rw [flip M R i,hh.1,hh.2]

end LinearArboricity.Cycles.StageRanks
