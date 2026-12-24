import LinearArboricity.BodyRatio

/-! Disjoint edge uses, complementary graphs and equality of the side
counts for any collection of whole edges in an expander. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Waiting
open Body

universe u

variable {V : Type u} [Fintype V] {I : Type*} {J U D : SimpleGraph V}
    {X Y : Finset V} {S : Finset I} {F : I → SimpleGraph V}

def joined (F : I → SimpleGraph V) (S : Finset I) : SimpleGraph V where
  Adj x y := ∃ i ∈ S, (F i).Adj x y
  symm _ _ h := by obtain ⟨i, hi, he⟩ := h; exact ⟨i, hi, he.symm⟩
  loopless _ h := by obtain ⟨_, _, he⟩ := h; exact he.ne rfl

def Apart (F : I → SimpleGraph V) (S : Finset I) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ x y, (F i).Adj x y → (F j).Adj x y → i = j

omit [Fintype V] in
lemma joined_le (h : ∀ i ∈ S, F i ≤ U) : joined F S ≤ U := by
  rintro _ _ ⟨i, hi, he⟩
  exact h i hi he

lemma Apart.degree (h : Apart F S) (v : V) :
    (joined F S).degree v = ∑ i ∈ S, (F i).degree v := by
  have he : (joined F S).neighborFinset v = S.biUnion (fun i => (F i).neighborFinset v) := by
    ext x
    simp [joined]
  have hd : (S : Set I).PairwiseDisjoint (fun i => (F i).neighborFinset v) := by
    intro i hi j hj hn
    refine disjoint_left.mpr fun x hx hy => hn (h i hi j hj v x ?_ ?_)
    · exact (mem_neighborFinset _ _ _).mp hx
    · exact (mem_neighborFinset _ _ _).mp hy
  rw [← card_neighborFinset_eq_degree, he, card_biUnion hd]
  rfl

attribute [local instance 2500] Body.adjDec

lemma removed (h : D ≤ U) (v : V) : (U \ D).degree v + D.degree v = U.degree v := by
  have he : (U \ D).neighborFinset v = U.neighborFinset v \ D.neighborFinset v := by
    ext x
    simp
  have hs : D.neighborFinset v ⊆ U.neighborFinset v :=
    fun _ e => (mem_neighborFinset _ _ _).mpr (h ((mem_neighborFinset _ _ _).mp e))
  rw [← card_neighborFinset_eq_degree, he]
  exact card_sdiff_add_card_eq_card hs

lemma remove_many (h : ∀ i ∈ S, F i ≤ U) (hd : Apart F S) (v : V) :
    (U \ joined F S).degree v + ∑ i ∈ S, (F i).degree v = U.degree v := by
  rw [← hd.degree]
  exact removed (joined_le h) _

lemma sides_eq (hs : Sides J X) (hu : X ∪ Y = verts J) (hd : Disjoint X Y) (hle : D ≤ J) :
    ∑ v ∈ X, D.degree v = ∑ v ∈ Y, D.degree v := by
  have hx : between D X Y = ∑ x ∈ X, D.degree x := by
    refine between_degree fun x h y hy => ?_
    have h' : y ∈ verts J := mem_verts.mpr ⟨x, (hle hy).symm⟩
    rw [← hu] at h'
    exact (mem_union.mp h').resolve_left ((hs _ _ (hle hy)).mp h)
  have hy : between D Y X = ∑ x ∈ Y, D.degree x :=
    between_degree fun x h y hy => (hs _ _ (hle hy).symm).mpr (disjoint_right.mp hd h)
  rw [← hx, ← hy, between_comm]

end LinearArboricity.Waiting
