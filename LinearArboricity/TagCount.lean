import LinearArboricity.TagLaw

/-! Counting the tags that one sign reads. Each position has one
expander, group and vertex. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest

universe u v w z a

variable {E : Type u} {V : Type v} {J : Type w} {I : Type z} {W : Type a}
    [Fintype V] [Fintype I] [Fintype J] [Fintype W]
    {T : J → I → V → Finset E} {name : E → W} {bit : E → Bool}
    {k K b N : ℝ} {cap : J → ℝ}

omit [Fintype W] in
theorem total_uses {X : Type*} [Fintype X] (a : X → Finset E) (name : E → W) (w : W)
    (h : ∀ i j e, e ∈ a i → e ∈ a j → i = j) :
    ∑ i, (mult a name i w : ℝ) =
      (((univ.biUnion a).filter fun e => name e = w).card : ℝ) := by
  let A (i) := fiber a name i w
  have hh : (↑(univ : Finset X) : Set X).PairwiseDisjoint A := by
    intro i _ j _ he
    exact disjoint_left.mpr fun e hi hj =>
      he (h _ _ e (mem_filter.mp hi).1 (mem_filter.mp hj).1)
  have he : univ.biUnion A = (univ.biUnion a).filter (fun e => name e = w) := by
    ext e
    simp [A,fiber,← exists_and_right]
  rw [← he,card_biUnion hh,Nat.cast_sum]
  rfl

def Distinct (T : J → I → V → Finset E) :=
  ∀ j i v l r u e, e ∈ T j i v → e ∈ T l r u → j = l ∧ i = r ∧ v = u

noncomputable def tags (T : J → I → V → Finset E) :=
  univ.biUnion (fun x : J × I × V => T x.1 x.2.1 x.2.2)

noncomputable def tagsAt (T : J → I → V → Finset E) (j : J) :=
  univ.biUnion (fun x : I × V => T j x.1 x.2)

theorem mem_tags {e : E} : e ∈ tags T ↔ ∃ j i v, e ∈ T j i v := by
  simp [tags]

omit [Fintype J] in
theorem mem_tagsAt {e : E} {j : J} : e ∈ tagsAt T j ↔ ∃ i v, e ∈ T j i v := by
  simp [tagsAt]

omit [Fintype W] in
theorem Distinct.total (h : Distinct T) (name : E → W) (w : W) :
    ∑ j, ∑ i, ∑ v, (uses T name j i v w : ℝ) =
    (((tags T).filter fun e => name e = w).card : ℝ) := by
  have hh (x y : J × I × V) (e) (hx : e ∈ T x.1 x.2.1 x.2.2)
      (hy : e ∈ T y.1 y.2.1 y.2.2) : x = y := by
    obtain ⟨hl,hr,hu⟩ := h _ _ _ _ _ _ _ hx hy
    exact Prod.ext hl (Prod.ext hr hu)
  unfold tags
  rw [← total_uses _ name w hh]
  simp only [Fintype.sum_prod_type,uses,mult,fiber]

omit [Fintype W] [Fintype J] in
theorem Distinct.each (h : Distinct T) (name : E → W) (w : W) (j : J) :
    ∑ i, ∑ v, (uses T name j i v w : ℝ) =
    (((tagsAt T j).filter fun e => name e = w).card : ℝ) := by
  have hh (x y : I × V) (e) (hx : e ∈ T j x.1 x.2)
      (hy : e ∈ T j y.1 y.2) : x = y := by
    obtain ⟨_,hr,hu⟩ := h _ _ _ _ _ _ _ hx hy
    exact Prod.ext hr hu
  unfold tagsAt
  rw [← total_uses _ name w hh]
  simp only [Fintype.sum_prod_type,uses,mult,fiber]

omit [Fintype W] [Fintype I] [Fintype V] in
theorem Distinct.vertex (h : Distinct T) (name : E → W) (w : W) (i : I) (v : V) :
    ∑ j, (uses T name j i v w : ℝ) =
    (((univ.biUnion (fun j => T j i v)).filter fun e => name e = w).card : ℝ) :=
  total_uses (fun j => T j i v) name w (fun _ _ _ he hf => (h _ _ _ _ _ _ _ he hf).1)

end LinearArboricity.Fragments
