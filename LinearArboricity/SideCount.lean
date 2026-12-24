import LinearArboricity.Side
import LinearArboricity.RealDegree

/-! Translating the balance of a category into counts on the two
copies, expressed using neighbors of the original vertex. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Signs

universe u v
variable {V : Type u} {C : Type v} [Fintype V] [Fintype C]
    {G H : SimpleGraph V} {k d : ℕ} {x y : V} {c : C} {cat : V → V → C}

variable {b : RealEdge G → Bool} {i : Bool}

omit [Fintype V] in
private theorem pos_eq {J : Type*} [Fintype J] (g : Ends J V) (b : J → Bool)
    (x : V) (i : Bool) (e : J) : e ∈ positions g b x i ↔ point g b i e = x :=
  mem_filter.trans (and_iff_right (mem_univ _))

omit [Fintype C] in
theorem position_side (e : RealEdge G) :
    e ∈ positions (bins (endsOf G) (kind G cat)) b (x,c) i ↔
      ∃ y, G.Adj x y ∧ cat x y = c ∧ side b x y = i ∧ s(x,y) = e.val := by
  let L := bins (endsOf G) (kind G cat)
  have he : point L b i e =
      (point (endsOf G) b i e,cat (point (endsOf G) b i e) (point (endsOf G) b (!i) e)) := by
    cases i <;> simp [point,L,bins,kind]
  rw [pos_eq,he,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl⟩
    have hh := point_edge b i e
    exact ⟨_,(mem_edgeSet _).mp (hh.symm ▸ (mem_edgeFinset.mp e.property)),rfl,
      (side_point b hh.symm i).mpr rfl,hh⟩
  · rintro ⟨y,ha,hc,hs,hh⟩
    have hx := (side_point b hh.symm i).mp hs
    have hy := (side_point b (hh.symm.trans Sym2.eq_swap) (!i)).mp (by
      rw [side_opp b ha,hs])
    exact ⟨hx,by rwa [hx,hy]⟩

omit [Fintype C] in
theorem position_count (b : RealEdge G → Bool) (x : V) (cat : V → V → C) (c : C) (i : Bool) :
    (positions (bins (endsOf G) (kind G cat)) b (x,c) i).card =
      ((G.neighborFinset x).filter (fun y => cat x y = c ∧ side b x y = i)).card := by
  let A := positions (bins (endsOf G) (kind G cat)) b (x,c) i
  let Y := (G.neighborFinset x).filter (fun y => cat x y = c ∧ side b x y = i)
  have he : A.image Subtype.val = Y.image (fun y => s(x,y)) := by
    ext e
    constructor
    · intro he
      obtain ⟨e,ha,rfl⟩ := mem_image.mp he
      obtain ⟨y,hy,hc,hs,hh⟩ := (position_side e).mp ha
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr hy,hc,hs⟩,hh⟩
    · intro he
      obtain ⟨y,hy,rfl⟩ := mem_image.mp he
      obtain ⟨hh,hc,hs⟩ := mem_filter.mp hy
      have ha := (mem_neighborFinset _ _ _).mp hh
      let e : RealEdge G := ⟨s(x,y),mem_edgeFinset.mpr ha⟩
      exact mem_image.mpr ⟨e,(position_side e).mpr ⟨y,ha,hc,hs,rfl⟩,rfl⟩
  have hh := congrArg Finset.card he
  rw [card_image_of_injective _ Subtype.val_injective,card_image_of_injective] at hh
  · exact hh
  · intro y z hyz
    rcases Sym2.eq_iff.mp hyz with h|h
    · exact h.2
    · exact h.2.trans h.1

end LinearArboricity.Splitting
