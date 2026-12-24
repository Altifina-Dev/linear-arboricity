import LinearArboricity.Components

/-! At most one loop in each component, chosen from the permitted hubs. -/

open Finset
open scoped Classical

namespace LinearArboricity.Signs

universe u v
variable {E : Type u} {V : Type v} [Fintype V] {S T D : Finset E}
    {x y : V} {e f : E} {i j : Bool}
    {g : Ends E V} {c : Ends E Bool}

noncomputable local instance (priority := 2500) sumDec : DecidableEq (E ⊕ V) :=
  Classical.typeDecidableEq _

theorem close_some (he : EvenAt g S) (c : Ends E Bool) (P : V → Prop)
    (hp : ∀ T ∈ components g S, ∃ x, Incident g T x ∧ P x)
    (F : Finset (Finset E)) (hf : F ⊆ components g S) :
    ∃ B : Finset V, (∀ x ∈ B, (∃ T ∈ F, Incident g T x) ∧ P x) ∧
      ∃ cs, Pieces (loops g) (both V c) ((F.biUnion id).disjSum B) cs := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅,by simp,[],by constructor <;> simp [project]⟩
  | @insert D F hn ih =>
    obtain ⟨B,hB,cs,hs⟩ := ih ((subset_insert _ _).trans hf)
    have hd := hf (mem_insert_self D F)
    obtain ⟨x,hx,hpx⟩ := hp D hd
    have hh := mem_components.mp hd
    obtain ⟨A,hA,ds,ht⟩ := close_component (hh.reaches x hx) (hh.even he) c
    have hn' {T} (hT : T ∈ F) {v} (hD : Incident g D v) (hv : Incident g T v) : False := by
      have hh' := mem_components.mp (hf (mem_insert_of_mem hT))
      exact hn ((hh.unique hh' hD hv).symm ▸ hT)
    refine ⟨A ∪ B,?_,ds ++ cs,?_⟩
    · intro v hv
      rcases mem_union.mp hv with ha|hb
      · obtain rfl := mem_singleton.mp (hA ha)
        exact ⟨⟨D,mem_insert_self _ _,hx⟩,hpx⟩
      · obtain ⟨⟨T,hT,ht'⟩,hp'⟩ := hB v hb
        exact ⟨⟨T,mem_insert_of_mem hT,ht'⟩,hp'⟩
    have hu : ((insert D F).biUnion id).disjSum (A ∪ B) =
        D.disjSum A ∪ (F.biUnion id).disjSum B := by
      ext z
      cases z <;> simp
    rw [hu]
    apply ht.append hs
    apply disjoint_left.mpr
    rintro (e|y) ha hb
    · simp only [inl_mem_disjSum,mem_biUnion,id_eq] at ha hb
      obtain ⟨T,hT,ht'⟩ := hb
      exact hn' hT ⟨e,ha,false,rfl⟩ ⟨e,ht',false,rfl⟩
    · have hy : y = x := mem_singleton.mp (hA (by simpa using ha))
      subst y
      obtain ⟨⟨T,hT,ht'⟩,_⟩ := hB x (by simpa using hb)
      exact hn' hT hx ht'

theorem close_all (he : EvenAt g S) (c : Ends E Bool) (P : V → Prop)
    (hp : ∀ T ∈ components g S, ∃ x, Incident g T x ∧ P x) :
    ∃ B : Finset V, (∀ x ∈ B, P x) ∧
      ∃ cs, Pieces (loops g) (both V c) (S.disjSum B) cs := by
  obtain ⟨B,hB,cs,hs⟩ := close_some he c P hp _ (Subset.refl _)
  have heq : (components g S).biUnion id = S := by
    ext e
    simp only [mem_biUnion,id_eq]
    exact ⟨fun ⟨T,hT,he⟩ => (mem_components.mp hT).inside he,has_component g⟩
  rw [heq] at hs
  exact ⟨B,fun x hx => (hB x hx).2,cs,hs⟩

end LinearArboricity.Signs
