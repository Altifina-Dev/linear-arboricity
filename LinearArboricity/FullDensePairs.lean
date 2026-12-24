import LinearArboricity.DenseTerminals

/-! Encoding prescribed pairs for Lemma 5.1. No adjacency in the host
graph is imposed on the elements of M. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.FullDense

universe u

open Dense

variable {V : Type u} {M : Finset (Sym2 V)} {x y z : V}

noncomputable def ends (M : Finset (Sym2 V)) := M.biUnion Sym2.toFinset

structure Pairs (M : Finset (Sym2 V)) : Prop where
  nonempty : M.Nonempty
  proper : ∀ e ∈ M, ¬ e.IsDiag
  apart : (M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset

lemma in_ends : x ∈ ends M ↔ ∃ y, s(x,y) ∈ M := by
  constructor
  · intro hx
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hx)
    exact ⟨y,he⟩
  · rintro ⟨y,hy⟩
    exact mem_biUnion.mpr ⟨_,hy,by simp⟩

lemma Pairs.ne (h : Pairs M) (he : s(x,y) ∈ M) : x ≠ y :=
  fun hx => h.proper _ he (Sym2.mk_isDiag_iff.mpr hx)

lemma Pairs.unique (h : Pairs M) (he : s(x,y) ∈ M) (hf : s(x,z) ∈ M) : y = z := by
  have hh : s(x,y) = s(x,z) := by
    by_contra hn
    exact disjoint_left.mp (h.apart he hf hn) (show x ∈ s(x,y).toFinset by simp) (by simp)
  have hy : y ∈ s(x,z) := hh ▸ Sym2.mem_mk_right _ _
  exact (Sym2.mem_iff.mp hy).resolve_left (h.ne he).symm

lemma Pairs.present (h : Pairs M) : (ends M).Nonempty := by
  obtain ⟨e,he⟩ := h.nonempty
  obtain ⟨x,y,rfl⟩ : ∃ x y, e = s(x,y) := Sym2.inductionOn e fun x y => ⟨x,y,rfl⟩
  exact ⟨x,in_ends.mpr ⟨_,he⟩⟩

lemma Pairs.mates (h : Pairs M) :
    ∃ p : V → V, PairsOn (ends M) p ∧ ∀ x y, s(x,y) ∈ M → y = p x := by
  have hex (v : V) : ∃ w, v ∈ ends M → s(v,w) ∈ M := by
    by_cases hv : v ∈ ends M
    · obtain ⟨w,hw⟩ := in_ends.mp hv
      exact ⟨w,fun _ => hw⟩
    exact ⟨v,fun hv' => (hv hv').elim⟩
  choose p hp using hex
  have he (v w : V) (hv : s(v,w) ∈ M) : w = p v :=
    h.unique hv (hp _ (in_ends.mpr ⟨_,hv⟩))
  refine ⟨p,?_,he⟩
  intro v hv
  have hh := hp v hv
  have hf : s(p v,v) ∈ M := by rwa [Sym2.eq_swap]
  exact ⟨in_ends.mpr ⟨_,hf⟩,h.ne hf,(he _ _ hf).symm⟩

end LinearArboricity.FullDense
