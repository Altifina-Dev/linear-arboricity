import LinearArboricity.InitialPacket

/-! Fix the orientations for all coarse groups, with virtual edges
still present. Keeping both ends together is then automatic. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Potential

universe u v
variable {V : Type u} [Fintype V] {C : Type v} [Fintype C]
    {G H : SimpleGraph V} {U X : Finset V} {o : V → V → Bool}
    {T E Y M : Finset (Sym2 V)} {c : V → V → C} {e : Sym2 V}
    {i j : Bool} {x y : V} {k d K : ℕ}

def DirectedSet (T : Finset (Sym2 V)) (o : V → V → Bool) : Prop :=
  ∀ x y, s(x,y) ∈ T → o y x = !o x y

theorem directed_edges (G : SimpleGraph V) (b : Signs.Full (endsOf G) k → Bool) :
    DirectedSet G.edgeFinset (side (fun e => b (.inl e))) :=
  fun _ _ he => side_opp _ (mem_edgeFinset.mp he)

noncomputable def extremity (o : V → V → Bool) (i : Bool) (e : Sym2 V) : V :=
  if o e.out.1 e.out.2 = i then e.out.1 else e.out.2

omit [Fintype V] in
theorem extremity_edge (o : V → V → Bool) (i : Bool) (e : Sym2 V) :
    s(extremity o i e,extremity o (!i) e) = e := by
  have hh : s(e.out.1,e.out.2) = e := e.out_eq
  cases i <;> cases h : o e.out.1 e.out.2 <;> simp [extremity,h] <;>
    first | exact hh | exact Sym2.eq_swap.trans hh

omit [Fintype V] in
theorem DirectedSet.oriented (h : DirectedSet T o) (he : e ∈ T) (i : Bool) :
    o (extremity o i e) (extremity o (!i) e) = i := by
  have hh : s(e.out.1,e.out.2) = e := e.out_eq
  have hc := h _ _ (hh.symm ▸ he : s(e.out.1,e.out.2) ∈ T)
  cases i <;> cases ht : o e.out.1 e.out.2 <;> simp [extremity,ht,hc]

omit [Fintype V] in
theorem DirectedSet.at_end (h : DirectedSet T o) (he : s(x,y) ∈ T) (ho : o x y = i) :
    extremity o i s(x,y) = x ∧ extremity o (!i) s(x,y) = y := by
  rcases Sym2.eq_iff.mp (extremity_edge o i s(x,y)) with h'|h'
  · exact h'
  · have hh := h.oriented he i
    rw [h'.1,h'.2,h _ _ he,ho] at hh
    cases i <;> contradiction

omit [Fintype V] in
theorem DirectedSet.sub (h : DirectedSet T o) (hs : E ⊆ T) : DirectedSet E o :=
  fun x y he => h x y (hs he)

end LinearArboricity.Splitting
