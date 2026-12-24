import LinearArboricity.FullBindEven
import LinearArboricity.TurnIncidence

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Sockets.Bind
open Signs Fragments Separation Splitting
open Channel Channel.Turn

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

variable {g : Wiring I V k} {S : Finset (Dart I V U J k)}
    {i : I} {x y : V} {j : J} {X : Finset V} {e : Sym2 V}

open TagTest

variable {W : Type u} [Fintype W] {m : ℕ} {P : Point I V J → Prop}
    {name : Dart I V U J k → W} {bit : Dart I V U J k → Bool}

omit [Fintype W] in
theorem incidence (h : Decision (tether g l R) (coeff l o k) (wires l H k) flagHub P m name bit) :
    Incidence (tagEnds l R k) (tags (pile l)) flagHub (pile l) (name ∘ inject J k) ∧
    Influence (tagEnds l R k) (tags (pile l)) flagHub m (name ∘ inject J k) := by
  refine ⟨⟨distinct l,fun _ ht => ht,?_,?_,?_,?_⟩,
    h.toInfluence.pull (inject J k) id (in_wires l H k)
      (by rintro (⟨i,e⟩|u) <;> intros <;> rfl) (by intros; rfl)⟩
  · intro e he
    obtain ⟨_,_,_,h⟩ := mem_tags.mp he
    obtain ⟨z,_,_,_,rfl⟩ := (in_pile _).mp h
    exact ⟨true,rfl⟩
  · intro j i v e he r u f hf hh
    obtain ⟨z,_,rfl,_,rfl⟩ := (in_pile _).mp he
    obtain ⟨t,_,rfl,_,rfl⟩ := (in_pile _).mp hf
    let a (v : Point I V J) := decide (v.1 = l.grp z)
    have ht (e) (_ : e ∈ wires l H k) : a (tether g l R e false) = a (tether g l R e true) :=
      by unfold a; rw [same_group]
    have hn : a (base (l.grp z) (l.vtx z) false) = a (base (l.grp t) (l.vtx t) false) :=
      h.same a ht (.inl z) (mem_wires.mpr trivial) (.inl t) (mem_wires.mpr trivial) hh
    simpa [a,base,eq_comm] using hn.symm
  · intro j i
    refine ⟨{Turn.port i j},by simp,?_⟩
    intro v e he
    obtain ⟨z,rfl,rfl,_,rfl⟩ := (in_pile _).mp he
    exact ⟨true,mem_singleton_self _⟩
  · intro i v
    refine ⟨{base i v false},by simp,?_⟩
    intro j e he
    obtain ⟨z,_,rfl,rfl,rfl⟩ := (in_pile _).mp he
    exact ⟨false,mem_singleton_self _⟩


end LinearArboricity.Sockets.Bind
