import LinearArboricity.WaitingLinkPair

/-! The induced continuation rule on ordinary edges. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs Sampling LocalLemma Sequence

variable {V E : Type*} {g : Ends E V} {c : Ends E Bool}
    {X Y S R F : Finset E} {r : ℕ} {u v w : V} {a b d : Dart E}

def Direct (g : Ends E V) (S : Finset E) (v u : V) (a : Dart E) :=
  a.1 ∈ S ∧ tail g a = v ∧ head g a = u

lemma Direct.endpoints_eq (h : Direct g S v u a) : endpoints g a.1 = s(v,u) := by
  rw [← h.2.1,← h.2.2]
  rcases a with ⟨e,b⟩
  cases b
  · rfl
  · exact Sym2.eq_swap

lemma Direct.unique (hr : 2 ≤ r) (ha : Direct g (ordinary g R r) v u a)
    (hb : Direct g (ordinary g R r) v u b) : a = b := by
  have he := simple hr ha.1 hb.1 (ha.endpoints_eq.trans hb.endpoints_eq.symm)
  rcases a with ⟨e,i⟩
  rcases b with ⟨f,j⟩
  change e = f at he
  subst f
  have hu := ha.2.1.trans hb.2.1.symm
  have hv := distinct (by omega : 1 ≤ r) ha.1
  cases i <;> cases j
  · rfl
  · exact False.elim (hv hu)
  · exact False.elim (hv hu.symm)
  · rfl

variable (g R) (hr : 2 ≤ r) (W : Twins V (Dart E))

def continuation : Continuation V W.Choice where
  link v x u w := ∃ a b, Direct g (ordinary g R r) v u a ∧ Direct g (ordinary g R r) v w b ∧
    W.pair v x a b
  sym := by
    rintro v x u w ⟨a,b,ha,hb,h⟩
    exact ⟨b,a,hb,ha,Twins.pair_sym h⟩
  unique := by
    rintro v x u w z ⟨a,b,ha,hb,h⟩ ⟨d,e,hd,he,h'⟩
    have hh := Direct.unique hr ha hd
    subst d
    have hh' := Twins.pair_unique h h'
    subst e
    exact hb.2.2.symm.trans he.2.2

lemma rare_large [Fintype V] {δ : ℝ} (hv : ((W.left v).card : ℝ)⁻¹ ≤ δ) :
    rare (continuation g R hr W) W.law δ v := by
  intro u w
  let L := continuation g R hr W
  change mean (W.law v) (event fun x => L.link v x u w) ≤ _
  by_cases hh : ∃ x, L.link v x u w
  · obtain ⟨x,a,b,ha,hb,_⟩ := hh
    have he : (fun y => L.link v y u w) = (fun y => W.pair v y a b) := by
      funext y
      apply propext
      constructor
      · rintro ⟨d,e,hd,he,hp⟩
        rwa [Direct.unique hr hd ha,Direct.unique hr he hb] at hp
      · exact fun h => ⟨a,b,ha,hb,h⟩
    rw [he]
    exact (W.pair_bound v a b).trans hv
  · push Not at hh
    have hd : 0 ≤ δ := le_trans (by positivity) hv
    simpa [mean,event,hh] using hd

end LinearArboricity.Terminal.Links
