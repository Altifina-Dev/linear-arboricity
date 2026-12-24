import LinearArboricity.TurnRoom

/-! A component without a free end contains an ordinary vertex.
It closes under unprescribed adjacency and under tag incidence. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

variable {S : Finset (Dart I V U J k)} {i : I} {x y : V}

noncomputable def vertices (l : Labels U J I V) (R : I → V → Finset V)
    (S : Finset (Dart I V U J k)) (i : I) :=
  univ.filter (fun x => Incident (ends l R k) S (base i x false))

noncomputable def family (l : Labels U J I V) (R : I → V → Finset V)
    (S : Finset (Dart I V U J k)) (i : I) :=
  univ.filter (fun j => Incident (ends l R k) S (port i j))

def plain (H : SimpleGraph V) (R : V → Finset V) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ y ∉ R x ∧ x ∉ R y
  symm _ _ h := ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless := fun _ h => h.1.ne rfl

omit [Fintype V] in
theorem plain_le (H : SimpleGraph V) (R : V → Finset V) : plain H R ≤ H :=
  fun _ _ h => h.1

variable (s : Suitable l H R o k) (c : Component (ends l R k) (wires l H k) S)

include c

theorem flip (ha : (H i).Adj x y) (he : actual k i x y ∈ S) :
    actual k i y x ∈ S := by
  apply c.closed (center i s(x,y)) ⟨_,he,true,rfl⟩ (actual k i y x) (mem_wires.mpr ha.symm) true
  change center i s(y,x) = _
  rw [Sym2.eq_swap]

omit [Fintype J] [Fintype I] [Fintype U] c in
theorem vertex_of_dart (he : actual k i x y ∈ S) (hx : y ∉ R i x) :
    x ∈ vertices l R S i := by
  refine mem_filter.mpr ⟨mem_univ _,_,he,false,?_⟩
  simp [actual,ends,hx]

theorem present (hx : x ∈ vertices l R S i) (ha : (plain (H i) (R i)).Adj x y) :
    actual k i x y ∈ S := by
  apply c.closed _ (mem_filter.mp hx).2 (actual k i x y) (mem_wires.mpr ha.1) false
  simp [actual,ends,ha.2.1]

theorem closed (hx : x ∈ vertices l R S i) (ha : (plain (H i) (R i)).Adj x y) :
    y ∈ vertices l R S i :=
  vertex_of_dart (flip c ha.1 (present c hx ha)) ha.2.2

theorem has_vertex (hh : ∀ i, ¬ Incident (ends l R k) S (idle i))
    (h : Suitable l H R o k) : ∃ i, (vertices l R S i).Nonempty := by
  obtain ⟨e,he⟩ := c.nonempty
  rcases e with z|⟨j,x,y⟩|⟨j,x,t⟩|⟨j,d⟩
  · exact ⟨l.grp z,l.vtx z,mem_filter.mpr ⟨mem_univ _,_,he,false,rfl⟩⟩
  · have ha : (H j).Adj x y := mem_wires.mp (c.inside he)
    by_cases hx : y ∈ R j x
    · exact ⟨j,y,vertex_of_dart (flip c ha he) ((h.asks j).separate _ _ hx)⟩
    · exact ⟨j,x,vertex_of_dart he hx⟩
  · exact (hh j ⟨_,he,true,rfl⟩).elim
  · exact (hh j ⟨_,he,false,rfl⟩).elim

end LinearArboricity.Channel.Turn
