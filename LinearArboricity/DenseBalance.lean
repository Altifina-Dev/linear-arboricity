import LinearArboricity.DenseStripDegree

/-! The two balance equations in v44 §5.3. We work on all of V,
extending both the current degrees and the demands by zero. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
  {F J : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {p : Fin q → V → V} {μ δ : ℝ}
  {f : Frame U q n} {ω : Placement n} {P : Finset (Cell n)} {g : Job n → Label n}

lemma Rerouted.filled (hr : Rerouted H f T I F ω m μ δ P g)
    (hp : Prepared H U T I p m n μ f F) (i : Fin q) (x : V) :
    (F i).degree x + (internal H f T I F ω g i).degree x + weight (T i) (I i) x +
      demand U T I F (internal H f T I F ω g) i x = if x ∈ U then 2 else 0 := by
  let J := internal H f T I F ω g
  have hj : J i ≤ interior H f.layers :=
    (internal_le _ _ _ _ _ _ _ _).trans (insideLayer_le f H)
  have he := hp.colored.ready i
  have ht := hp.valid.disjoint i
  by_cases hx : x ∈ U
  · have hb : (F i).degree x + (J i).degree x + weight (T i) (I i) x ≤ 2 := by
      by_cases hjx : 0 < (J i).degree x
      · obtain ⟨y, hy⟩ := ((J i).degree_pos_iff_exists_adj x).mp hjx
        obtain ⟨_, hn, hz⟩ := hr.ordinary_edge hy
        have ha := not_or.mp (mt mem_union.mpr hn)
        simp only [hz, weight, if_neg ha.1, if_neg ha.2]
        have := hr.matching i x
        change (J i).degree x ≤ 1 at this
        omega
      rw [Nat.eq_zero_of_not_pos hjx, add_zero]
      by_cases he' : x ∈ U \ f.layers
      · exact (he.filled x he').le
      obtain ⟨h1, h0⟩ := he.leaves x he'
      by_cases ha : x ∈ T i
      · rw [h0 (mem_union_left _ ha)]
        simp [weight, ha, disjoint_left.mp ht ha]
      by_cases hb : x ∈ I i
      · rw [h0 (mem_union_right _ hb)]
        simp [weight, ha, hb]
      simp [weight, ha, hb, h1.trans (by decide : 1 ≤ 2)]
    rw [demand, if_pos hx, if_pos hx]
    exact Nat.add_sub_of_le hb
  · have hnot : x ∉ f.layers := fun h => hx (f.subset h)
    have hF : (F i).degree x = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro h
      obtain ⟨y, hy⟩ := ((F i).degree_pos_iff_exists_adj x).mp h
      exact hx (hp.valid.confined (hp.colored.partition.2.1 i hy).1)
    have ha : x ∉ T i := fun h => hx (hp.valid.terms i h)
    have hb : x ∉ I i := fun h => hx (hp.valid.isolates i h)
    have hJ := exterior_zero hj hnot
    unfold J at hJ
    simp [hF, hJ, weight, ha, hb, demand, hx]

lemma strips_sum (hc : Nat.Coprime n 30) (H : SimpleGraph V) (f : Frame U q n)
    (ω : Placement n) (x : V) :
    ∑ i, (strips H f ω i).degree x = (between H f).degree x := by
  let G := fun i => strips H f ω i
  have he : (between H f).neighborFinset x = univ.biUnion (fun i => (G i).neighborFinset x) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, mem_biUnion, mem_univ, true_and]
    exact ⟨fun h => ((strips_unique hc H f ω x y).mp h).exists,
      fun ⟨_, h⟩ => h.1⟩
  have hd : (univ : Finset (Fin q)).toSet.PairwiseDisjoint (fun i => (G i).neighborFinset x) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro y hi hj
    rw [SimpleGraph.mem_neighborFinset] at hi hj
    exact hij (((strips_unique hc H f ω x y).mp hi.1).unique hi hj)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he, card_biUnion hd]
  rfl

omit [NeZero n] in
lemma layer_degree_split (H : SimpleGraph V) (f : Frame U q n) (x : V) :
    (interior H f.layers).degree x = (insideLayer f H).degree x + (between H f).degree x := by
  have he : (interior H f.layers).neighborFinset x =
      (insideLayer f H).neighborFinset x ∪ (between H f).neighborFinset x := by
    ext y
    simp only [mem_union, SimpleGraph.mem_neighborFinset]
    constructor
    · intro h
      by_cases hh : (insideLayer f H).Adj x y
      · exact .inl hh
      · exact .inr ⟨h, hh⟩
    · exact fun h => h.elim (fun h => insideLayer_le _ _ h) And.left
  have hd : Disjoint ((insideLayer f H).neighborFinset x) ((between H f).neighborFinset x) := by
    apply disjoint_left.mpr
    intro y hy hz
    rw [SimpleGraph.mem_neighborFinset] at hy hz
    exact hz.2 hy
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he, card_union_of_disjoint hd]
  rfl

lemma Rerouted.row_sum (hr : Rerouted H f T I F ω m μ δ P g)
    (hp : Prepared H U T I p m n μ f F) (x : V) :
    ∑ i, (strips H f ω i).degree x =
      ∑ i, demand U T I F (internal H f T I F ω g) i x := by
  have he := sum_congr (rfl : (univ : Finset (Fin q)) = univ) (fun i _ => hr.filled hp i x)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, ← hp.colored.partition.degree_eq_sum, ← (hr.partition hp.coprime).degree_eq_sum]
    at he
  by_cases hx : x ∈ U
  · have hh : H = touching H (U \ f.layers) ⊔ interior H f.layers := by
      rw [hp.valid.touching_eq]
      ext x y
      constructor
      · intro h
        by_cases hx : x ∈ f.layers
        · by_cases hy : y ∈ f.layers
          · exact .inr ⟨h, hx, hy⟩
          · exact .inl ⟨h, by simp [hx, hy]⟩
        · exact .inl ⟨h, by simp [hx]⟩
      · exact fun h => h.elim And.left And.left
    have hd := degree_glued hh (hp.valid.touching_eq f.layers).le le_rfl x
    rw [if_pos hx] at he
    rw [strips_sum hp.coprime]
    have := hp.valid.wheel x hx
    have := layer_degree_split H f x
    omega
  · rw [if_neg hx] at he
    rw [strips_sum hp.coprime, exterior_zero (L := between H f) (G := H)
      (U := f.layers) (fun _ _ h => h.1) (fun h => hx (f.subset h))]
    omega

lemma Rerouted.column_even (hr : Rerouted H f T I F ω m μ δ P g)
    (hp : Prepared H U T I p m n μ f F) (i : Fin q) :
    (∑ x, demand U T I F (internal H f T I F ω g) i x) % 2 = 0 := by
  have he := sum_congr (rfl : (univ : Finset V) = univ) (fun x _ => hr.filled hp i x)
  have hw : ∑ x, weight (T i) (I i) x = 2 + 2 * (I i).card := by
    unfold weight
    rw [sum_add_distrib, ← mul_sum, indicator_sum (subset_univ (T i)),
      indicator_sum (subset_univ (I i)), hp.one]
  have hu : (∑ x : V, if x ∈ U then 2 else 0 : ℕ) = U.card * 2 := by simp
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, hw, hu,
    SimpleGraph.sum_degrees_eq_twice_card_edges, SimpleGraph.sum_degrees_eq_twice_card_edges] at he
  omega

end LinearArboricity.Dense.Template
