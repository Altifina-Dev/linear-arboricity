import LinearArboricity.ChoiceSpare

/-!
# Reattaching the missed labels in §6.1

Each chosen spare edge joins two unused matching components. Adding these
edges one by one creates no cycle, because no two choices touch the same
matching component.
-/

open scoped Classical
open Finset SimpleGraph

namespace LinearArboricity.Cycles

universe u v

variable {V : Type u} {J : Type v} {M B H : SimpleGraph V} {x y : V}

def joins (B : SimpleGraph V) (f : J → Sym2 V) (S : Finset J) : SimpleGraph V :=
  B ⊔ fromEdgeSet (f '' (S : Set J))

theorem mem_joins {e : Sym2 V} {f : J → Sym2 V} {S : Finset J}
    (hn : ∀ j, ¬ (f j).IsDiag) :
    e ∈ (joins B f S).edgeSet ↔ e ∈ B.edgeSet ∨ ∃ j ∈ S, f j = e := by
  rw [joins, edgeSet_sup, Set.mem_union, edgeSet_fromEdgeSet]
  apply or_congr_right
  constructor
  · exact fun h ↦ h.1
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj, rfl⟩, hn j⟩

theorem joins_insert (M B : SimpleGraph V) (f : J → Sym2 V) (S : Finset J)
    {i : J} (hi : f i = s(x, y)) :
    M ⊔ joins B f (insert i S) = addEdge (M ⊔ joins B f S) x y := by
  rw [joins, coe_insert, Set.image_insert_eq, hi, ← Set.singleton_union, fromEdgeSet_union,
    addEdge, joins]
  ac_rfl

variable [Fintype V]

noncomputable local instance (priority := 2500) adjDec (L : SimpleGraph V) :
    DecidableRel L.Adj := fun _ _ ↦ Classical.propDecidable _

/-- Every path starting in an untouched matching component stays there. -/
theorem reachable_matching (hm : ∀ z, M.degree z ≤ 1)
    (hfix : ∀ z, x = z ∨ M.Adj x z → ∀ w, H.Adj z w → M.Adj z w)
    (hr : H.Reachable x y) : x = y ∨ M.Adj x y := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact .inl rfl
  | @tail z w _ hzw ih =>
    have h := hfix z ih w hzw
    rcases ih with rfl | hxz
    · exact .inr h
    · have hcard : (M.neighborFinset z).card ≤ 1 := hm z
      exact .inl (card_le_one_iff.mp hcard ((M.mem_neighborFinset _ _).mpr hxz.symm)
        ((M.mem_neighborFinset _ _).mpr h))

theorem linear_join (h : IsLinearForest H) (hxy : ¬ H.Reachable x y)
    (hx : H.degree x ≤ 1) (hy : H.degree y ≤ 1) :
    IsLinearForest (addEdge H x y) := by
  have hn : ¬ H.Adj x y := fun h ↦ hxy h.reachable
  have hne : x ≠ y := by rintro rfl; exact hxy .rfl
  refine ⟨acyclic_addEdge h.1 hxy, fun z ↦ ?_⟩
  by_cases hzx : z = x
  · rw [hzx, degree_addEdge_left hne hn]
    omega
  by_cases hzy : z = y
  · rw [hzy, degree_addEdge_right hne hn]
    omega
  rw [degree_addEdge_of_ne hzx hzy]
  exact h.2 z

theorem joins_forest (hm : ∀ x, M.degree x ≤ 1) (hlin : IsLinearForest (M ⊔ B))
    (f : J → Sym2 V) (hn : ∀ j, ¬ (f j).IsDiag) (haway : ∀ j, f j ∉ M.edgeSet)
    (hfree : ∀ j, ∀ x ∈ f j, ∀ z, x = z ∨ M.Adj x z → ∀ w, ¬ B.Adj z w)
    (hsep : ∀ i j, i ≠ j → ¬ Touch M (f i) (f j)) (S : Finset J) :
    IsLinearForest (M ⊔ joins B f S) := by
  induction S using Finset.induction_on with
  | empty => simpa [joins] using hlin
  | @insert i S hi ih =>
    obtain ⟨x, y, he⟩ : ∃ x y, f i = s(x, y) := by
      exact Sym2.inductionOn (f i) (fun x y ↦ ⟨x, y, rfl⟩)
    let K := M ⊔ joins B f S
    have hfix (a) (ha : a ∈ f i) (z) (hz : a = z ∨ M.Adj a z) (w)
        (hzw : K.Adj z w) : M.Adj z w := by
      rcases (sup_adj _ _ _ _).mp hzw with hadj | hadj
      · exact hadj
      · have hm' : s(z, w) ∈ (joins B f S).edgeSet := hadj
        rcases (mem_joins hn).mp hm' with hb | ⟨j, hj, hj'⟩
        · exact False.elim (hfree i a ha z hz w hb)
        · exact False.elim (hsep i j (fun e ↦ hi (e.symm ▸ hj))
            ⟨a, ha, z, hj'.symm ▸ Sym2.mem_mk_left _ _, hz⟩)
    have hdeg (a) (ha : a ∈ f i) : K.degree a ≤ 1 := by
      suffices K.neighborFinset a ⊆ M.neighborFinset a from
        le_trans (card_le_card this) (hm a)
      intro w hw
      exact (M.mem_neighborFinset _ _).mpr
        (hfix a ha a (.inl rfl) w ((K.mem_neighborFinset _ _).mp hw))
    have hx : x ∈ f i := he.symm ▸ Sym2.mem_mk_left _ _
    have hy : y ∈ f i := he.symm ▸ Sym2.mem_mk_right _ _
    rw [joins_insert M B f S he]
    refine linear_join (H := K) ih ?_ (hdeg x hx) (hdeg y hy)
    intro hr
    rcases reachable_matching hm (hfix x hx) hr with rfl | hxy
    · exact hn i (by rw [he]; rfl)
    · exact haway i (he.symm ▸ (show s(x, y) ∈ M.edgeSet from hxy))

end LinearArboricity.Cycles
