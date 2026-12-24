import LinearArboricity.Positions
import LinearArboricity.Packets

/-! A simple graph as a system of paired positions. The initial choice
of representative of an unordered edge has no effect on incidence. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Signs

universe u v
variable {V : Type u} {C : Type v} [Fintype V] [Fintype C]
    {G H : SimpleGraph V} {k d : ℕ} {x y : V} {c : C} {cat : V → V → C}

abbrev RealEdge (G : SimpleGraph V) := ↥G.edgeFinset

noncomputable def endsOf (G : SimpleGraph V) : Ends (RealEdge G) V :=
  fun e b => if b then e.val.out.2 else e.val.out.1

variable {e : RealEdge G}

theorem ends_edge (e : RealEdge G) (i : Bool) :
    s(endsOf G e i,endsOf G e (!i)) = e.val := by
  cases i
  · exact e.val.out_eq
  · rw [Sym2.eq_swap]
    exact e.val.out_eq

theorem ends_adj (e : RealEdge G) (i : Bool) :
    G.Adj (endsOf G e i) (endsOf G e (!i)) := by
  rw [← mem_edgeSet,ends_edge]
  exact mem_edgeFinset.mp e.property

noncomputable def kind (G : SimpleGraph V) (cat : V → V → C) : Ends (RealEdge G) C :=
  fun e i => cat (endsOf G e i) (endsOf G e (!i))

theorem ends_at (he : e.val = s(x,y)) :
    ∃ i, endsOf G e i = x ∧ endsOf G e (!i) = y := by
  rcases Sym2.eq_iff.mp ((ends_edge e false).trans he) with h' | h'
  · exact ⟨false,h'⟩
  · exact ⟨true,h'.2,h'.1⟩

theorem ends_at_iff (e : RealEdge G) (x : V) :
    x ∈ e.val ↔ ∃ i, endsOf G e i = x := by
  rw [← ends_edge e false,Sym2.mem_iff]
  constructor
  · rintro (he|he)
    · exact ⟨false,he.symm⟩
    · exact ⟨true,he.symm⟩
  · rintro ⟨(_|_),he⟩
    · exact Or.inl he.symm
    · exact Or.inr he.symm

omit [Fintype C] in
theorem ends_kind (e : RealEdge G) (x : V) (cat : V → V → C) (c : C) :
    (∃ i, bins (endsOf G) (kind G cat) e i = (x,c)) ↔
      ∃ y, G.Adj x y ∧ cat x y = c ∧ s(x,y) = e.val := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hi
    subst x
    exact ⟨_,ends_adj e i,h₂,ends_edge e i⟩
  · rintro ⟨y,_,hc,he⟩
    obtain ⟨i,hi,hj⟩ := ends_at he.symm
    exact ⟨i,by simp [bins,kind,hi,hj,hc]⟩

end LinearArboricity.Splitting
