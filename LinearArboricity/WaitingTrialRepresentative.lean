import LinearArboricity.WaitingTrialMerge

/-! Every nonempty trial component contains a hub or the free
vertex. Its representative can therefore be taken from Option U,
with none denoting a component containing a free end. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Signs Splitting Links

variable {V U I : Type*} [Fintype V] [Fintype I] [Fintype U]
    {G : SimpleGraph V} {T K : Finset V} {p : V → V → Bool}
    {Q : Finset (Option U)} {a : V × Bool} {D : Input V I U}

omit [Fintype V] in
lemma site_slot (T : Finset V) (p : V → V → Bool) (v u : V) :
    site T (slot T p v u) = slot T p v u := by
  by_cases hv : v ∈ T <;> simp [site,slot,hv]

omit [Fintype V] in
lemma slots_eq (h : site T a = a) : slots T a = required T a.1 := by
  rw [← h]
  by_cases hv : a.1 ∈ T <;> simp [slots,site,required,hv]

namespace Input

abbrev same (D : Input V I U) (G : SimpleGraph V) (T : Finset V) (p : V → V → Bool) :=
  joined (D.ends G T p ∅) univ

lemma real_same (D : Input V I U) (T : Finset V) (p : V → V → Bool)
    {v u : V} (h : G.Adj v u) :
    D.same G T p (.inl (slot T p v u)) (.inl (slot T p u v)) := by
  let e : RealEdge G := ⟨s(v,u),mem_edgeFinset.mpr h⟩
  obtain ⟨b,hv,hu⟩ := ends_at (e := e) (x := v) (y := u) rfl
  have hh := joined_edge (g := D.ends G T p ∅) (mem_univ (.inl e)) b (!b)
  simpa only [ends,Bool.not_not,hv,hu] using hh

lemma tag_same (D : Input V I U) (G : SimpleGraph V) (T : Finset V) (p : V → V → Bool)
    (i : I) : D.same G T p (.inl (site T (D.place i))) (.inr (D.node i)) :=
  joined_edge (g := D.ends G T p ∅) (e := .inr (.inl i)) (mem_univ _) false true

lemma anchored (h : D.Full G T p) (he : Exposed G T p) (ha : site T a = a) :
    ∃ u, D.same G T p (.inl a) (.inr u) := by
  by_contra! hn
  let C := univ.filter fun b => site T b = b ∧ D.same G T p (.inl a) (.inl b)
  have hc : Saturated G T p C := by
    refine ⟨fun v u hu => ?_,fun b hb => ?_⟩
    · simp only [C,mem_filter,mem_univ,true_and,site_slot]
      have ht := D.real_same T p hu
      exact ⟨fun h => h.trans ht,fun h => h.trans ht.symm⟩
    · obtain ⟨_,hb,hj⟩ := mem_filter.mp hb
      have hh : D.used T b = ∅ := by
        refine eq_empty_of_forall_notMem fun i hi => ?_
        have ht := D.tag_same G T p i
        rw [(mem_filter.mp hi).2] at ht
        exact hn _ (hj.trans ht)
      have ht := h b
      rw [hh,card_empty,add_zero,slots_eq hb] at ht
      exact ht
  have ha' : a ∈ C := mem_filter.mpr ⟨mem_univ _,ha,fun _ _ => Iff.rfl⟩
  rw [he _ hc] at ha'
  exact notMem_empty _ ha'

def anchors (D : Input V I U) (G : SimpleGraph V) (T : Finset V) (p : V → V → Bool)
    (a : Point V U) (u : Option U) := D.same G T p a (.inr u)

noncomputable def selectAnchor (F : Option U → Prop) : Option U :=
  if h : ∃ u, F u then h.choose else none

noncomputable def trial (D : Input V I U) (G : SimpleGraph V) (T : Finset V) (p : V → V → Bool) :
    Ends ↥T (Option U) :=
  fun i b => selectAnchor (D.anchors G T p (.inl (i.val,b)))

lemma representative (h : D.Full G T p) (he : Exposed G T p) (i : ↥T) (b : Bool) :
    D.same G T p (.inl (i.val,b)) (.inr (D.trial G T p i b)) := by
  have ht : ∃ u, D.anchors G T p (.inl (i.val,b)) u :=
    anchored h he (by simp [site,i.property])
  rw [trial,selectAnchor,dif_pos ht]
  exact ht.choose_spec

end Input
end LinearArboricity.Terminal.Project
