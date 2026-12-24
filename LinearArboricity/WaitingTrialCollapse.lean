import LinearArboricity.WaitingTrialRepresentative
import LinearArboricity.WaitingRetain

/-! Merging the unretained parts carries trial paths to paths. In a
component avoiding all free ends, the permissions imply both parts
of every retained vertex stay together. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Signs Splitting Links

variable {V U I : Type*} [Fintype V] [Fintype I] [Fintype U]
    {G : SimpleGraph V} {T K : Finset V} {p : V → V → Bool}
    {Q : Finset (Option U)} {a : V × Bool} {D : Input V I U}
    {z y : Point V U}

noncomputable def collapse (K : Finset V) : Point V U → Point V U :=
  Sum.elim (Sum.inl ∘ site K) Sum.inr

omit [Fintype V] in
lemma collapse_site (hk : K ⊆ T) (a : V × Bool) : site K (site T a) = site K a := by
  by_cases hv : a.1 ∈ K
  · simp [site,hv,hk hv]
  · simp [site,hv]

def relocate (G : SimpleGraph V) (Q : Finset (Option U)) :
    Edge G I (∅ : Finset (Option U)) → Edge G I Q
  | .inl e => .inl e
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr a) => False.elim (notMem_empty _ a.1.property)

namespace Input

abbrev linked (D : Input V I U) (G : SimpleGraph V) (K : Finset V) (p : V → V → Bool)
    (Q : Finset (Option U)) := joined (D.ends G K p Q) univ

def Permitted (D : Input V I U) (G : SimpleGraph V) (T K : Finset V) (p : V → V → Bool)
    (Q : Finset (Option U)) :=
  ∀ X : Option U → Prop, (∀ e : ↥T, e.val ∉ K → OnSide (D.trial G T p) X e) →
    (∃ e, ¬OnSide (D.trial G T p) X e) → ∃ v ∈ Q, X v

omit [Fintype I] [Fintype U] in
lemma relocate_collapse (hk : K ⊆ T) (e : Edge G I (∅ : Finset (Option U))) (b : Bool) :
    collapse K (D.ends G T p ∅ e b) = D.ends G K p Q (relocate G Q e) b := by
  rcases e with e|i|a
  · exact congrArg Sum.inl (collapse_site hk (endsOf G e b,p (endsOf G e b) (endsOf G e (!b))))
  · cases b
    · exact congrArg Sum.inl (collapse_site hk (D.place i))
    · rfl
  · exact False.elim (notMem_empty _ a.1.property)

lemma merge (hk : K ⊆ T) (Q : Finset (Option U)) (h : D.same G T p z y) :
    D.linked G K p Q (collapse K z) (collapse K y) := by
  intro F hF
  let R := univ.filter fun a => collapse K a ∈ F
  have hr : Links.stable (D.ends G T p ∅) univ R := by
    intro e _ b he
    simp only [R,mem_filter,mem_univ,true_and,relocate_collapse (Q := Q) hk] at he ⊢
    exact hF _ (mem_univ _) _ he
  simpa only [R,mem_filter,mem_univ,true_and] using h R hr

lemma permitted_free {u : Option U} (hu : u ∈ Q) :
    D.linked G K p Q (.inr u) (.inr none) := by
  cases u with
  | none => exact fun _ _ => Iff.rfl
  | some u =>
    exact joined_edge (g := D.ends G K p Q)
      (e := .inr (.inr (⟨u,hu⟩,false))) (mem_univ _) true false

lemma same_parts (h : D.Full G T p) (he : Exposed G T p) (hk : K ⊆ T)
    (hp : D.Permitted G T K p Q) (hz : ¬ D.linked G K p Q z (.inr none))
    {v : V} (hv : v ∈ K) :
    D.linked G K p Q z (.inl (v,false)) ↔ D.linked G K p Q z (.inl (v,true)) := by
  let X := fun u => D.linked G K p Q z (.inr u)
  have hh (e : ↥T) (b : Bool) :
      D.linked G K p Q z (.inl (site K (e.val,b))) ↔ X (D.trial G T p e b) := by
    have hm := merge hk Q (representative h he e b)
    exact ⟨fun h => h.trans hm,fun h => h.trans hm.symm⟩
  have hc : ∀ e : ↥T, e.val ∉ K → OnSide (D.trial G T p) X e := by
    intro e hn
    rw [OnSide,← hh,← hh]
    simp [site,hn]
  have ho : OnSide (D.trial G T p) X ⟨v,hk hv⟩ := by
    by_contra hn
    obtain ⟨u,hu,hh⟩ := hp X hc ⟨_,hn⟩
    exact hz (hh.trans (permitted_free hu))
  rw [OnSide,← hh,← hh] at ho
  simpa only [site,if_pos hv] using ho

end Input
end LinearArboricity.Terminal.Project
