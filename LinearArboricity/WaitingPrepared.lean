import LinearArboricity.WaitingChooseLinks
import LinearArboricity.WaitingOrdinary

/-! Preparation of the raw signed multigraph. Stripping leaves a
spanning set of edges and preserves parity and the total sign. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs Directions

variable {V E : Type*} {g : Ends E V} {c : Ends E Bool}
    {X Y S R F : Finset E} {r : ℕ} {u v : V} {e f : E}

lemma Strips.parity (h : Strips g c r S R) (hf : Disjoint F S)
    (hu : ∃ k, degree g (F ∪ S) v = 2*k) : ∃ k, degree g (F ∪ R) v = 2*k := by
  induction h with
  | stop => exact hu
  | @take S R X hx _ he _ _ _ ih =>
    apply ih (hf.mono_right sdiff_subset)
    have hh : F ∪ (S \ X) = (F ∪ S) \ X := by
      ext e
      by_cases h : e ∈ F
      · have hn : e ∉ X := fun he => disjoint_left.mp hf h (hx he)
        simp [h,hn]
      · simp [h]
    rw [hh]
    have hv : degree g ((F ∪ S) \ X) v + degree g X v = degree g (F ∪ S) v :=
      sum_sdiff (hx.trans subset_union_right)
    obtain ⟨k,hk⟩ := hu
    obtain ⟨j,hj⟩ := he v
    exact ⟨k-j,by omega⟩

lemma preserve [Fintype V] {b : E → Bool} (hs : Spans g S ∅ univ F b)
    (hr : R ⊆ S) (hx : ConnectedAt g S v) : ConnectedAt g (F ∪ R) v := by
  intro T ht hc e he d
  have hh (f) (hf : f ∈ F) : OnSide g (fun z => z ∈ T) f :=
    ⟨hc f (mem_union_left _ hf) false,hc f (mem_union_left _ hf) true⟩
  have hu (f) (hf : f ∈ S) (a : Bool) : g f a ∈ T → g f (!a) ∈ T :=
    ((same_iff _ _ _ a).mp
      (hs.covers _ (by simp [Same]) hh f hf (by simp) (by simp))).mp
  exact hx T ht hu e (union_subset hs.subset hr he) d

structure Prepared (g : Ends E V) (c : Ends E Bool) (S : Finset E) (r : ℕ)
    (F R : Finset E) (a : E → Bool) : Prop where
  inside : F ⊆ S
  disjoint : Disjoint F R
  strips : Strips g c r (S \ F) R
  reduced : Reduced g c R r
  charge : ∀ v, ((F ∪ exceptional g R r).filter fun e => g e (a e) = v).card ≤ 2
  connected : ∀ v, ConnectedAt g S v → ConnectedAt g (F ∪ R) v
  parity : ∀ v, (∃ k, degree g S v = 2*k) → ∃ k, degree g (F ∪ R) v = 2*k
  signs : ∏ e ∈ F ∪ R, factor c e = ∏ e ∈ S, factor c e
  girth : Girth (graph g (ordinary g R r)) r

theorem prepare [Fintype V] (g : Ends E V) (c : Ends E Bool) (S : Finset E) (r : ℕ) :
    ∃ F R a, Prepared g c S r F R a := by
  obtain ⟨F,b,hf⟩ := span g S ∅ univ (by simp)
  obtain ⟨R,hr,hred⟩ := strip g c r (S \ F)
  have hd : Disjoint F (S \ F) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have hd' := hd.mono_right hr.sub
  obtain ⟨a,ha⟩ := charges hred hd' (b := b) fun e he f hf' => hf.unique e he f hf'
  have hu : F ∪ (S \ F) = S := by
    ext e
    by_cases h : e ∈ F
    · simp [h,hf.subset h]
    · simp [h]
  refine ⟨F,R,a,hf.subset,hd',hr,hred,ha,
    fun _ => preserve hf (hr.sub.trans sdiff_subset),?_,?_,girth _ _ _⟩
  · intro v h
    exact hr.parity hd (by rwa [hu])
  · rw [prod_union hd',hr.factor,← prod_union hd,hu]

lemma Prepared.second (a : E → Bool) (p : Prepared g c S r F R a)
    (hc : ConnectedAt g S v) (he : EvenAt g S)
    (hf : ∏ e ∈ S, factor c e = 1) :
    ∃ f : E → Bool, ∀ u, ∑ e ∈ F ∪ R, contribution g c u e (f e) = 0 := by
  obtain ⟨q,cs,_,hs⟩ := even_signs (p.connected _ hc) (fun u => p.parity u (he u)) c
  obtain ⟨f,_,hh⟩ := hs true (fun _ => true)
  exact ⟨f,fun u => by simpa [p.signs,hf] using hh u⟩

lemma Prepared.free [Fintype V] (a : E → Bool) (p : Prepared g c S r F R a)
    (hc : ConnectedAt g S v) {free : V → Prop} (hv : free v)
    (he : ∀ u, ¬free u → ∃ k, degree g S u = 2*k) :
    ∃ f : E → Bool, ∀ u, ¬free u → ∑ e ∈ F ∪ R, contribution g c u e (f e) = 0 := by
  obtain ⟨q,cs,_,hs⟩ := free_signs (p.connected _ hc) hv
    (fun u hu => p.parity u (he u hu)) c
  obtain ⟨f,_,hh⟩ := hs true (fun _ => true)
  exact ⟨f,hh⟩

end LinearArboricity.Terminal.Links
