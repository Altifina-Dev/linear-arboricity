import LinearArboricity.WaitingTrialMark

/-! Assigning actual pair indices to tags, vacancies, and the two
auxiliary edges at each allowed hub. The latter occupy distinct
extra positions even if their initial signs agree. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project.Input
open Signs Splitting Links Free.Slots

variable {V U I : Type*} [Fintype V] [Fintype I] [Fintype U]
    {G : SimpleGraph V} {T K : Finset V} {p : V → V → Bool}
    {Q : Finset (Option U)} {D : Input V I U} {x : Edge G I Q → Bool}

structure Placement (D : Input V I U) (K : Finset V) (p : V → V → Bool)
    (Q : Finset (Option U)) {s : Sym2 V → Bool} (S : Free.Slots G s)
    (pos : Term I Q → Position V (Extra Q)) : Prop where
  balanced : ∀ u, ∑ i ∈ atHub (D.outlet Q) u, value (D.coeff Q i)*value (pos i).2 = 0
  distinct : Function.Injective pos
  free : ∀ i, S.MateFree (fun _ => false) (pos i)
  real : ∀ v ∈ K, ∀ u, G.Adj v u → S.number v u = p v u
  mark : ∀ i, ∃ b, (pos (.inl i)).1 = .inl ((D.place i).1,b) ∧
    ((D.place i).1 ∈ K → b = (D.place i).2)
  extra : ∀ a, (pos (.inr a)).1 = .inr a

namespace Numbering

variable (N : D.Numbering K p x)

noncomputable def pos : Term I Q → Position V (Extra Q)
  | .inl i => N.mark (site K (D.place i)) (.inr (.inl i),false)
  | .inr a => (.inr a,x (.inr (.inr a)))

omit [Fintype V] in
lemma site_fixed (K : Finset V) (a : V × Bool) : site K (site K a) = site K a :=
  collapse_site (Subset.refl _) a

lemma positions_inj : Function.Injective N.pos := by
  rintro (i|a) (j|b) h
  · have hh := N.distinct (site_fixed K (D.place i)) (site_fixed K (D.place j))
      (e := (.inr (.inl i),false)) (f := (.inr (.inl j),false)) rfl rfl h
    exact Sum.inr.inj (congrArg Prod.fst hh)
  · simp [pos,mark] at h
  · simp [pos,mark] at h
  · simp [pos] at h
    exact congrArg Sum.inr h.1

lemma positions_free (i : Term I Q) : N.pairing.MateFree (fun _ => false) (N.pos i) := by
  intro v u hu he
  rw [at_pair _ hu] at he
  cases i with
  | inl i =>
    have hh := N.distinct (site_slot K p v u) (site_fixed K (D.place i))
      (f := (.inr (.inl i),false)) (dart_tail hu) rfl he
    exact Sum.noConfusion (congrArg Prod.fst hh)
  | inr a => simp [pos,mark] at he

theorem place (hx : D.Solution G K p Q x) : D.Placement K p Q N.pairing N.pos := by
  refine ⟨?_,N.positions_inj,N.positions_free,fun _ hv _ hu => N.retained hv hu,?_,fun a => rfl⟩
  · intro u
    have hh := hx (.inr (some u)) (by simp)
    rw [hub_sum] at hh
    refine Eq.trans (sum_congr rfl ?_) hh
    intro i _
    cases i <;> rfl
  · intro i
    refine ⟨_,rfl,fun hi => ?_⟩
    rw [N.fixed (site K (D.place i)) _ _ hi]
    simp [site,hi]

end Numbering

theorem placement (h : D.Full G T p) (he : Exposed G T p) (hk : K ⊆ T)
    (hp : D.Permitted G T K p Q) (hd : D.Equal Q) :
    ∃ (s : Sym2 V → Bool) (S : Free.Slots G s) (pos : Term I Q → Position V (Extra Q)),
      D.Placement K p Q S pos := by
  obtain ⟨x,hx⟩ := solve h he hk hp hd
  obtain ⟨N⟩ := number (h.mono hk) hx
  exact ⟨_,_,_,N.place hx⟩

end LinearArboricity.Terminal.Project.Input
