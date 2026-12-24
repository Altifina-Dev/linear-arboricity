import LinearArboricity.TurnEven

/-! Pull back the controllers of the darts to the original tag labels.
Each tag has one ordinary endpoint and one hub. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

open TagTest

variable {W : Type u} [Fintype W] {m : ℕ} {P : Point I V J → Prop}
    {name : Dart I V U J k → W} {bit : Dart I V U J k → Bool}

noncomputable def inject (J : Type u) (k : ℕ) : Arc V I U ↪ Dart I V U J k where
  toFun := Sum.elim (fun p => actual k p.1 p.2.out.1 p.2.out.2) Sum.inl
  inj' := by
    rintro (⟨i,e⟩|z) (⟨j,f⟩|t) h
    · have h' : (i,e.out.1,e.out.2) = (j,f.out.1,f.out.2) :=
        Sum.inl.inj (Sum.inr.inj h)
      obtain ⟨hij,hp⟩ := Prod.mk.inj h'
      obtain ⟨hx,hy⟩ := Prod.mk.inj hp
      subst j
      have hh : e = f := by
        calc
          _ = s(e.out.1,e.out.2) := e.out_eq.symm
          _ = s(f.out.1,f.out.2) := by rw [hx,hy]
          _ = f := f.out_eq
      rw [hh]
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (Sum.inl.inj h)

noncomputable def tagEnds (l : Labels U J I V) (R : I → V → Finset V) (k : ℕ) :
    Ends (Arc V I U) (Point I V J) := ends l R k ∘ inject J k

theorem in_wires (l : Labels U J I V) (H : I → SimpleGraph V) (k : ℕ)
    (e : Arc V I U) (he : e ∈ tags (pile l)) : inject J k e ∈ wires l H k := by
  obtain ⟨_,_,_,h⟩ := mem_tags.mp he
  obtain ⟨z,_,_,_,rfl⟩ := (in_pile _).mp h
  exact mem_wires.mpr trivial

omit [Fintype W] in
theorem incidence (h : Decision (ends l R k) (coeff l o k) (wires l H k) flagHub P m name bit) :
    Incidence (tagEnds l R k) (tags (pile l)) flagHub (pile l) (name ∘ inject J k) ∧
    Influence (tagEnds l R k) (tags (pile l)) flagHub m (name ∘ inject J k) := by
  refine ⟨⟨distinct l,fun _ ht => ht,?_,?_,?_,?_⟩,
    h.toInfluence.pull (inject J k) id (in_wires l H k)
      (by intros; rfl) (by intros; rfl)⟩
  · intro e he
    obtain ⟨_,_,_,h⟩ := mem_tags.mp he
    obtain ⟨z,_,_,_,rfl⟩ := (in_pile _).mp h
    exact ⟨true,rfl⟩
  · intro j i v e he r u f hf hh
    obtain ⟨z,_,rfl,_,rfl⟩ := (in_pile _).mp he
    obtain ⟨t,_,rfl,_,rfl⟩ := (in_pile _).mp hf
    let a (v : Point I V J) := decide (v.1 = l.grp z)
    have ht (e) (_ : e ∈ wires l H k) : a (ends l R k e false) = a (ends l R k e true) :=
      by unfold a; rw [ends_group]
    have hn : a (base (l.grp z) (l.vtx z) false) = a (base (l.grp t) (l.vtx t) false) :=
      h.same a ht (.inl z) (mem_wires.mpr trivial) (.inl t) (mem_wires.mpr trivial) hh
    simpa [a,base,eq_comm] using hn.symm
  · intro j i
    refine ⟨{port i j},by simp,?_⟩
    intro v e he
    obtain ⟨z,rfl,rfl,_,rfl⟩ := (in_pile _).mp he
    exact ⟨true,mem_singleton_self _⟩
  · intro i v
    refine ⟨{base i v false},by simp,?_⟩
    intro j e he
    obtain ⟨z,_,rfl,rfl,rfl⟩ := (in_pile _).mp he
    exact ⟨false,mem_singleton_self _⟩

end LinearArboricity.Channel.Turn
