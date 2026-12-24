import LinearArboricity.CycleSets

/-! Finite indexing for the lists in §12, independent of walk orientation. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Cycles

universe u

variable {V : Type u} [Fintype V] {n q : ℕ} {G : SimpleGraph V}
    {F : Fin q → SimpleGraph V} {r : Fin q} {C : Fin n → SimpleGraph V}

structure Coloring (G : SimpleGraph V) (F : Fin q → SimpleGraph V) (r : Fin q) : Prop where
  sub : ∀ i, F i ≤ G
  unique : ∀ x y, G.Adj x y → ∃! i, (F i).Adj x y
  receiver : IsLinearForest (F r)
  degree : ∀ i, i ≠ r → ∀ v, (F i).degree v ≤ 2

def InColor (F : Fin q → SimpleGraph V) (r : Fin q) (H : SimpleGraph V) : Prop :=
  ∃ (i : Fin q), i ≠ r ∧ ∃ (x : V) (p : (F i).Walk x x), p.IsCycle ∧ H.edgeSet = p.edgeSet

structure Index (F : Fin q → SimpleGraph V) (r : Fin q)
    (C : Fin n → SimpleGraph V) : Prop where
  injective : Function.Injective C
  inColor : ∀ i, InColor F r (C i)
  covers : ∀ i, i ≠ r → ∀ v (p : (F i).Walk v v), p.IsCycle →
    ∃ j, (C j).edgeSet = p.edgeSet

theorem enumerate (F : Fin q → SimpleGraph V) (r : Fin q) :
    ∃ (n : ℕ) (C : Fin n → SimpleGraph V), Index F r C := by
  let S := {H : SimpleGraph V // InColor F r H}
  let e := (Fintype.equivFin S).symm
  refine ⟨_, fun j => (e j).val, fun _ _ he => e.injective (Subtype.ext he),
    fun j => (e j).property, ?_⟩
  intro i hi x p hp
  have h : (fromEdgeSet p.edgeSet).edgeSet = p.edgeSet := by
    rw [edgeSet_fromEdgeSet]
    exact Set.Subset.antisymm (fun _ hx => hx.1) fun _ hx =>
      ⟨hx, (F i).not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet hx)⟩
  let H : S := ⟨fromEdgeSet p.edgeSet, i, hi, x, p, hp, h⟩
  exact ⟨e.symm H, by rw [e.apply_symm_apply]; exact h⟩

omit [Fintype V] in
theorem Index.sub (a : Index F r C) (j : Fin n) : ∃ i, i ≠ r ∧ C j ≤ F i := by
  obtain ⟨i, hi, x, p, _, he⟩ := a.inColor j
  refine ⟨i, hi, ?_⟩
  intro u v ha
  have hh : s(u,v) ∈ (C j).edgeSet := ha
  rw [he] at hh
  exact p.edges_subset_edgeSet hh

theorem Index.two (a : Index F r C) (h : Coloring G F r) (j : Fin n) (x : V) :
    (C j).degree x ≤ 2 := by
  obtain ⟨i, hi, hs⟩ := a.sub j
  exact (degree_le_of_le hs).trans (h.degree i hi x)

theorem Index.separate (a : Index F r C) (h : Coloring G F r) :
    Pairwise fun i j => Disjoint (C i).edgeSet (C j).edgeSet := by
  intro i j hij
  refine Set.disjoint_left.mpr fun e he he' => ?_
  obtain ⟨x, y, rfl⟩ : ∃ x y, e = s(x,y) := Sym2.inductionOn e fun x y => ⟨x,y,rfl⟩
  obtain ⟨c, hc, u, p, hp, ep⟩ := a.inColor i
  obtain ⟨c', _, v, q', hq, eq⟩ := a.inColor j
  rw [ep] at he
  rw [eq] at he'
  have ha : (F c).Adj x y := p.edges_subset_edgeSet he
  have hb : (F c').Adj x y := q'.edges_subset_edgeSet he'
  have ee := (h.unique _ _ (h.sub c ha)).unique ha hb
  subst c'
  apply hij
  apply a.injective
  apply edgeSet_injective
  rw [ep, eq]
  have hx := p.fst_mem_support_of_mem_edges he
  have hx' := q'.fst_mem_support_of_mem_edges he'
  exact Set.Subset.antisymm (cycle_subset_cycle (h.degree c hc) hq hx' hx)
    (cycle_subset_cycle (h.degree c hc) hp hx hx')

end LinearArboricity.Cycles
