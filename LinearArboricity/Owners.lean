import LinearArboricity.ReadCuts

/-! The sign variables on the actual edges. We only assign a role
to the name of an edge when that edge belongs to the chosen walks. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open Signs

universe u v w

variable {E : Type u} {V : Type v} {J : Type w}
    {L : List (List (Signed E))} {S : Finset E} {C : Finset (Signed E)}
    {g : Ends E V} {c : Ends E Bool}

structure Assignment (L : List (List (Signed E))) (C : Finset (Signed E))
    (S : Finset E) (name : E → Signed E) (bit : E → Bool) : Prop where
  finds : ∀ e ∈ S, ∃ d : Bool, (((e,d),bit e),name e) ∈ batch C L

theorem assignment (h : (project L.flatten).toFinset = S) (C : Finset (Signed E)) :
    ∃ name bit, Assignment L C S name bit := by
  have he (e : E) : ∃ (i : Signed E) (b d : Bool), e ∈ S →
      (((e,d),b),i) ∈ batch C L := by
    by_cases ha : e ∈ S
    · rw [← h,project,← batch_fst C L,List.map_map] at ha
      obtain ⟨⟨⟨⟨f,d⟩,b⟩,i⟩,hi,hf⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      change f = e at hf
      subst f
      exact ⟨i,b,d,fun _ => hi⟩
    · exact ⟨((e,false),false),false,false,fun he => (ha he).elim⟩
  choose name bit dir hb using he
  exact ⟨name,bit,⟨fun e he => ⟨dir e,hb e he⟩⟩⟩

variable {name : E → Signed E} {bit : E → Bool}

theorem Assignment.read (h : Assignment L C S name bit) (x : Signed E → Bool)
    {b : E → Bool} (hb : ∀ a ∈ cutAll (cuts C x) (initial x) L, b a.1.1 = a.2) :
    ∀ e ∈ S, b e = (x (name e) == bit e) := by
  intro e he
  obtain ⟨_,ha⟩ := h.finds e he
  exact edge_values C x hb _ ha

theorem Assignment.card (h : Assignment L C S name bit) {q : Signed E → Bool}
    (i : Signed E) (T : Finset E) (ht : T ⊆ S)
    (hu : ∀ a ∈ L.flatten, a.1.1 ∈ T → q a) :
    (T.filter fun e => name e = i).card ≤ load q i (batch C L) := by
  let R := (batch C L).filter (fun x => q x.1 && @decide (x.2 = i) (Classical.propDecidable _))
  refine le_trans ?_ (show R.toFinset.card ≤ R.length from List.toFinset_card_le R)
  apply card_le_card_of_surjOn (fun a => a.1.1.1)
  intro e he
  obtain ⟨he,hm⟩ := mem_filter.mp he
  obtain ⟨d,hb⟩ := h.finds e (ht he)
  have ha : ((e,d),bit e) ∈ L.flatten := by
    rw [← batch_fst C L]
    exact List.mem_map.mpr ⟨_,hb,rfl⟩
  refine ⟨_,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hb,?_⟩),rfl⟩
  exact Bool.and_eq_true_iff.mpr ⟨hu _ ha he,by simp [hm]⟩

theorem node_bound {p : List (Signed E)}
    (hc : Circuit (before g c) (after g c) p)
    (v : V) (q : Signed E → Bool)
    (ht : ∀ a ∈ p, q a → tail g a.1 = v ∨ head g a.1 = v) :
    (p.filter q).length ≤ 4 := by
  let P := fun s : V × Bool => decide (s.1 = v)
  obtain ⟨x,hx⟩ := hc.2.2
  have hh := touch (P := P) (q := q) hx (fun a ha he =>
    (ht a ha he).imp (fun h => decide_eq_true h) (fun h => decide_eq_true h))
  have hl : (p.filter (P ∘ before g c)).length ≤ 2 := at_most_two hc.2.1 v
  omega

theorem Assignment.node (h : Assignment L C S name bit) (hp : Pieces g c S L)
    (i : Signed E) (T : Finset E) (ht : T ⊆ S) (v : V)
    (hv : ∀ e ∈ T, ∃ d, g e d = v) :
    (T.filter fun e => name e = i).card ≤ 4 := by
  let q := fun a : Signed E => decide (a.1.1 ∈ T)
  refine (h.card (q := q) i T ht (fun _ _ ha => decide_eq_true ha)).trans ?_
  apply load_local (List.Nodup.of_map _ hp.nodup)
  intro p hmem
  apply node_bound (hp.closed p hmem) v
  rintro ⟨⟨e,d⟩,s⟩ _ ha
  obtain ⟨t,ht⟩ := hv e (of_decide_eq_true ha)
  cases d <;> cases t <;> simp [head,tail,ht]

end LinearArboricity.Fragments
