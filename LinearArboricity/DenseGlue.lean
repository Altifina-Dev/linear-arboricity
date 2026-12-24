import LinearArboricity.DenseTerminals

/-! Gluing the prescribed internal paths to the exterior forests, v44 §5.
Any cycle would give a nonempty union of prescribed pairs in which every
terminal has an exterior partner. This contradicts the choice of pairs. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense

universe u

variable {V : Type u} [Fintype V] {G H L : SimpleGraph V} {q : ℕ}
  {F K : Fin q → SimpleGraph V} {U A : Finset V} {p : V → V} {x : V}

/-- G induced on U, with all vertices outside U retained as isolates. -/
def interior (G : SimpleGraph V) (U : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ U ∧ y ∈ U
  symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless _ h := h.1.ne rfl

lemma interior_degree (G : SimpleGraph V) (hx : x ∈ U) :
    (interior G U).degree x = degIn G U x := by
  refine congrArg Finset.card ?_
  ext y
  simp [interior, hx, and_comm]

lemma exterior_zero (hi : L ≤ interior G U) (hx : x ∉ U) : L.degree x = 0 := by
  by_contra hn
  obtain ⟨y, hy⟩ := (L.degree_pos_iff_exists_adj x).mp (Nat.pos_of_ne_zero hn)
  exact hx (hi hy).2.1

lemma degree_glued {J : SimpleGraph V} (hj : J = H ⊔ L)
    (ho : H ≤ outsideClusters G {U}) (hi : L ≤ interior G U) (x : V) :
    J.degree x = H.degree x + L.degree x := by
  have he : J.neighborFinset x = H.neighborFinset x ∪ L.neighborFinset x := by
    ext y
    simp [hj, SimpleGraph.sup_adj]
  have hd : Disjoint (H.neighborFinset x) (L.neighborFinset x) := by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    have hu := (hi ((L.mem_neighborFinset x y).mp hz)).2
    exact (ho ((H.mem_neighborFinset x y).mp hy)).2 _ (mem_singleton_self _) hu.1 hu.2
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he, card_union_of_disjoint hd]
  rfl

lemma glue_linear {J : SimpleGraph V} (hj : J = H ⊔ L)
    (hH : IsLinearForest H) (hL : IsLinearForest L)
    (ho : H ≤ outsideClusters G {U}) (hi : L ≤ interior G U)
    (ha : ∀ x ∈ A, H.degree x = 0)
    (hs : Safe (terminals H U A) (linked H) p) (hp : PairsOn (terminals H U A) p)
    (hd : ∀ x ∈ U, L.degree x + weight (terminals H U A) (isolated H U) x = 2)
    (hr : ∀ x ∈ terminals H U A, L.Reachable x (p x)) : IsLinearForest J := by
  have hHJ : H ≤ J := by rw [hj]; exact le_sup_left
  have hLJ : L ≤ J := by rw [hj]; exact le_sup_right
  have htotal (z) (hz : z ∈ U) :
      L.degree z + (H.degree z + if z ∈ A then 1 else 0) = 2 := by
    rw [← weight_eq hH ha hz]
    exact hd z hz
  have hdeg : ∀ z, J.degree z ≤ 2 := by
    intro z
    rw [degree_glued hj ho hi]
    by_cases hz : z ∈ U
    · have := htotal z hz
      omega
    · rw [exterior_zero hi hz, add_zero]
      exact hH.2 z
  refine ⟨?_, hdeg⟩
  intro x w hw
  let R := J.Reachable x
  let B := (terminals H U A).filter R
  have sat (z) (hz : R z) : H.degree z + L.degree z = 2 :=
    (degree_glued hj ho hi z).symm.trans (saturated hdeg hw hz)
  have hmem (z) (hz : R z) (hz' : H.degree z = 1) : z ∈ B := by
    have hzu : z ∈ U := by
      by_contra hnu
      have := sat z hz
      rw [exterior_zero hi hnu, hz'] at this
      contradiction
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hzu, .inl hz'⟩, hz⟩
  have hne : B.Nonempty := by
    obtain ⟨z, hxz, hz⟩ := reaches_leaf hH x
    have rz : R z := hxz.mono hHJ
    by_cases hz1 : H.degree z = 1
    · exact ⟨z, hmem z rz hz1⟩
    have hl : L.degree z = 2 := by have := sat z rz; omega
    obtain ⟨y, hzy, hy⟩ := reaches_leaf hL z
    have ry : R y := SimpleGraph.Reachable.trans rz (hzy.mono hLJ)
    have hny : y ≠ z := by rintro rfl; omega
    have hpos := linked_pos (H := L) (x := y) (y := z) ⟨hny.symm, hzy.symm⟩
    exact ⟨y, hmem y ry (by have := sat y ry; omega)⟩
  have hclosed : ∀ z ∈ B, p z ∈ B := by
    intro z hz
    obtain ⟨ht, rz⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(hp z ht).1,
      SimpleGraph.Reachable.trans rz ((hr z ht).mono hLJ)⟩
  obtain ⟨z, hz, hfree⟩ := hs B (filter_subset _ _) hne hclosed
  obtain ⟨ht, rz⟩ := mem_filter.mp hz
  have hdz : H.degree z = 1 := by
    obtain ⟨hzu, hz1 | hza⟩ := mem_filter.mp ht
    · exact hz1
    · have ht' := htotal z hzu
      rw [if_pos hza] at ht'
      have := sat z rz
      omega
  obtain ⟨y, ⟨hyz, hzy, hdy⟩, _⟩ := other_endpoint hH hdz
  have ry : R y := SimpleGraph.Reachable.trans rz (hzy.mono hHJ)
  exact hfree y (hmem y ry hdy) ⟨hyz, hzy⟩

lemma glue_partitions (hF : Partitions (outsideClusters G {U}) F)
    (hK : Partitions (interior G U) K) (hlin : ∀ i, IsLinearForest (F i ⊔ K i)) :
    Partitions G (fun i => F i ⊔ K i) := by
  refine ⟨hlin, fun i => sup_le (fun _ _ h => (hF.2.1 i h).1)
    (fun _ _ h => (hK.2.1 i h).1), ?_⟩
  intro x y
  by_cases hu : x ∈ U ∧ y ∈ U
  · have hn : ∀ i, ¬ (F i).Adj x y := fun i h =>
      (hF.2.1 i h).2 _ (mem_singleton_self _) hu.1 hu.2
    simp only [SimpleGraph.sup_adj, hn, false_or, ← hK.2.2]
    exact ⟨fun h => ⟨h, hu⟩, And.left⟩
  · have hn : ∀ i, ¬ (K i).Adj x y := fun i h => hu (hK.2.1 i h).2
    simp only [SimpleGraph.sup_adj, hn, or_false, ← hF.2.2]
    refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
    intro W hw hx hy
    obtain rfl := mem_singleton.mp hw
    exact hu ⟨hx, hy⟩

end LinearArboricity.Dense
