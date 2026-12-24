import LinearArboricity.RealEdge

/-! A choice of the outgoing end of each edge specifies which copy of
each vertex it uses. This information persists when groups are split. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Signs

universe u v
variable {V : Type u} {C : Type v} [Fintype V] [Fintype C]
    {G H : SimpleGraph V} {k d : ℕ} {x y : V} {c : C} {cat : V → V → C}

variable {b : RealEdge G → Bool} {e : RealEdge G} {i : Bool}

noncomputable def side (b : RealEdge G → Bool) (x y : V) :=
  decide (∃ e : RealEdge G, e.val = s(x,y) ∧ point (endsOf G) b true e = x)

theorem side_true (b : RealEdge G → Bool) (he : e.val = s(x,y)) :
    side b x y = true ↔ point (endsOf G) b true e = x := by
  rw [side,decide_eq_true_iff]
  constructor
  · rintro ⟨e',he',hh⟩
    rwa [← show e' = e from Subtype.ext (he'.trans he.symm)]
  · exact fun h => ⟨e,he,h⟩

theorem point_edge (b : RealEdge G → Bool) (i : Bool) (e : RealEdge G) :
    s(point (endsOf G) b i e,point (endsOf G) b (!i) e) = e.val := by
  cases i
  · exact ends_edge e (b e)
  · simpa [point] using ends_edge e (!(b e))

theorem point_ne (b : RealEdge G → Bool) (e : RealEdge G) :
    point (endsOf G) b false e ≠ point (endsOf G) b true e :=
  (ends_adj e (b e)).ne

theorem side_point (b : RealEdge G → Bool) (he : e.val = s(x,y)) (i : Bool) :
    side b x y = i ↔ point (endsOf G) b i e = x := by
  cases i
  · have hh := side_true b he
    rcases Sym2.eq_iff.mp ((point_edge b false e).trans he) with h | h
    · have hne : point (endsOf G) b true e ≠ x := h.1 ▸ (point_ne b e).symm
      have hf : side b x y = false := by simpa using mt hh.mp hne
      exact iff_of_true hf h.1
    · have ht := hh.mpr h.2
      exact iff_of_false (by simp [ht]) (fun h' => point_ne b e (h'.trans h.2.symm))
  · exact side_true b he

theorem side_opp (b : RealEdge G → Bool) (h : G.Adj x y) :
    side b y x = !side b x y := by
  let e : RealEdge G := ⟨s(x,y),mem_edgeFinset.mpr h⟩
  have he : e.val = s(x,y) := rfl
  have hx := (side_point b he (side b x y)).mp rfl
  apply (side_point b (he.trans Sym2.eq_swap) _).mpr
  rcases Sym2.eq_iff.mp ((point_edge b (side b x y) e).trans he) with h' | h'
  · exact h'.2
  · exact (h.ne (hx.symm.trans h'.1)).elim

end LinearArboricity.Splitting
