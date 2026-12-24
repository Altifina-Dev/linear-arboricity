import LinearArboricity.DenseMiddle

/-! Delete a two-edge path x–z–y for a prescribed pair in color c.
The new isolated vertices are x, y and z. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense

universe u

variable {V : Type u} [Fintype V] {H : SimpleGraph V} {q : ℕ} {U : Finset V}
  {T I : Fin q → Finset V} {p : Fin q → V → V} {γ : ℝ} {x y z : V} {c : Fin q}

structure Short (H : SimpleGraph V) (U : Finset V) (T I : Fin q → Finset V)
    (p : Fin q → V → V) (c : Fin q) (x y z : V) : Prop where
  valid : Valid H U T I p
  extra : 2 < (T c).card
  left : x ∈ T c
  mate : p c x = y
  xz : H.Adj x z
  yz : H.Adj y z
  fresh : z ∉ T c ∪ I c

def removePath (H : SimpleGraph V) (x y z : V) : SimpleGraph V :=
  eraseEdge (eraseEdge H y z) x z

noncomputable def fewer (T : Fin q → Finset V) (c : Fin q) (x y : V) (i : Fin q) : Finset V :=
  if i = c then ((T i).erase x).erase y else T i

noncomputable def more (I : Fin q → Finset V) (c : Fin q) (x y z : V) (i : Fin q) : Finset V :=
  if i = c then insert z (insert y (insert x (I i))) else I i

noncomputable def increment (x y v : V) : ℕ := if v = x ∨ v = y then 1 else 0

lemma degree_increment (hne : x ≠ z) (hn : ¬ H.Adj x z) (v : V) :
    (addEdge H x z).degree v = H.degree v + increment x z v := by
  by_cases hv : v = x
  · subst v
    simp [increment, degree_addEdge_left hne hn]
  by_cases hv' : v = z
  · subst v
    simp [increment, degree_addEdge_right hne hn]
  simp [increment, hv, hv', degree_addEdge_of_ne hv hv']

namespace Short

variable (s : Short H U T I p c x y z)
include s

lemma right : y ∈ T c := s.mate ▸ (s.valid.pairs c x s.left).1

lemma ne : y ≠ x := s.mate ▸ (s.valid.pairs c x s.left).2.1

lemma reverse : p c y = x := by rw [← s.mate]; exact (s.valid.pairs c x s.left).2.2

lemma count : (fewer T c x y c).card + 2 = (T c).card := by
  simp only [fewer, if_true, card_erase_of_mem (mem_erase.mpr ⟨s.ne, s.right⟩),
    card_erase_of_mem s.left]
  have := s.extra
  omega

lemma left_present : (eraseEdge H y z).Adj x z := by
  apply (eraseEdge_adj _ _ _ _ _).mpr
  exact ⟨s.xz, by simp [s.ne.symm, s.xz.ne]⟩

lemma degree_drop (v : V) : H.degree v =
    (removePath H x y z).degree v + increment x z v + increment y z v := by
  have ha := degree_increment s.xz.ne (eraseEdge_missing (eraseEdge H y z) x z) v
  have hb := degree_increment s.yz.ne (eraseEdge_missing H y z) v
  rw [add_eraseEdge s.left_present] at ha
  rw [add_eraseEdge s.yz] at hb
  rw [hb, ha]
  rfl

lemma support_eq : fewer T c x y c ∪ more I c x y z c = insert z (T c ∪ I c) := by
  ext v
  by_cases hv : v = x
  · simp [hv, fewer, more, s.left]
  by_cases hv' : v = y
  · simp [hv', fewer, more, s.right]
  simp [fewer, more, hv, hv']

lemma weight_change (v : V) :
    weight (fewer T c x y c) (more I c x y z c) v =
    weight (T c) (I c) v + increment x z v + increment y z v := by
  by_cases hv : v = x
  · have hx := disjoint_left.mp (s.valid.disjoint c) s.left
    simp [hv, weight, fewer, more, increment, s.left, hx, s.ne.symm, s.xz.ne]
  by_cases hv' : v = y
  · have hy := disjoint_left.mp (s.valid.disjoint c) s.right
    simp [hv', weight, fewer, more, increment, s.right, hy, s.ne, s.yz.ne]
  by_cases hvz : v = z
  · have ht := not_or.mp (mt mem_union.mpr s.fresh)
    simp [hvz, weight, fewer, more, increment, ht.1, ht.2]
  simp [weight, fewer, more, increment, hv, hv', hvz]

lemma weight_sum_change (v : V) :
    ∑ i, weight (fewer T c x y i) (more I c x y z i) v =
    ∑ i, weight (T i) (I i) v + increment x z v + increment y z v := by
  have he : ∑ i ∈ univ.erase c, weight (fewer T c x y i) (more I c x y z i) v =
      ∑ i ∈ univ.erase c, weight (T i) (I i) v := by
    refine sum_congr rfl fun i hi => ?_
    simp [fewer, more, (mem_erase.mp hi).1]
  rw [← add_sum_erase univ _ (mem_univ c), ← add_sum_erase univ _ (mem_univ c),
    he, s.weight_change]
  omega

lemma restricted : Valid (removePath H x y z) U (fewer T c x y) (more I c x y z) p := by
  have htu : ∀ i, fewer T c x y i ⊆ T i := by
    intro i
    unfold fewer
    split
    · exact (erase_subset _ _).trans (erase_subset _ _)
    · exact Subset.refl _
  refine ⟨fun _ _ h => s.valid.confined h.1.1, fun i => (htu i).trans (s.valid.terms i),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = c
    · subst i
      simp only [more, if_true]
      exact insert_subset (s.valid.confined s.xz.symm) (insert_subset (s.valid.terms c s.right)
        (insert_subset (s.valid.terms c s.left) (s.valid.isolates c)))
    · simpa [more, hi] using s.valid.isolates i
  · intro i
    by_cases hi : i = c
    · subst i
      apply disjoint_left.mpr
      intro v hv hv'
      simp only [fewer, more, if_true, mem_erase, mem_insert] at hv hv'
      rcases hv' with rfl | rfl | rfl | h
      · exact s.fresh (mem_union_left _ hv.2.2)
      · exact hv.1 rfl
      · exact hv.2.1 rfl
      · exact disjoint_left.mp (s.valid.disjoint c) hv.2.2 h
    · simpa [fewer, more, hi] using s.valid.disjoint i
  · intro i
    by_cases hi : i = c
    · subst i
      exact card_pos.mp (by have := s.count; have := s.extra; omega)
    · simpa [fewer, hi] using s.valid.nonempty i
  · intro i v hv
    obtain ⟨hpt, hne, hpp⟩ := s.valid.pairs i v (htu i hv)
    refine ⟨?_, hne, hpp⟩
    by_cases hi : i = c
    · subst i
      simp only [fewer, if_true, mem_erase] at hv ⊢
      refine ⟨?_, ?_, hpt⟩
      · intro he
        rw [he, s.reverse] at hpp
        exact hv.2.1 hpp.symm
      · intro he
        rw [he, s.mate] at hpp
        exact hv.1 hpp.symm
    · simpa [fewer, hi] using hpt
  · intro v hv
    rw [s.weight_sum_change]
    have := s.valid.wheel v hv
    have := s.degree_drop v
    omega

end Short

end LinearArboricity.Dense
