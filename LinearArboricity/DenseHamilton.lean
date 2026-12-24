import LinearArboricity.DenseSubdivide

/-!
The color-removal step only needs Hamilton-connectedness in a graph in
which each vertex misses fewer than one fifth of the vertices. We prove
this special case by enlarging a path with prescribed ends.
-/

open scoped Classical
open Finset

namespace LinearArboricity.Dense

universe u

variable {V : Type u} [Fintype V] {H P : SimpleGraph V} {x y : V} {W : Finset V} {m : ℕ}

noncomputable def used (P : SimpleGraph V) : Finset V :=
  univ.filter fun v => 0 < P.degree v

@[simp] lemma mem_used {z : V} : z ∈ used P ↔ 0 < P.degree z := by simp [used]

private lemma cover_by_neighbors (hp : IsLinearForest P)
    {B : Finset V} (h : ∀ a b, P.Adj a b → a ∈ B ∨ b ∈ B) :
    (used P).card ≤ 3 * B.card := by
  have hs : used P ⊆ B ∪ B.biUnion (fun x => P.neighborFinset x) := by
    intro a ha
    obtain ⟨b, hb⟩ := (P.degree_pos_iff_exists_adj a).mp (mem_used.mp ha)
    rcases h a b hb with h' | h'
    · exact mem_union_left _ h'
    · exact mem_union_right _ (mem_biUnion.mpr ⟨b, h', (P.mem_neighborFinset b a).mpr hb.symm⟩)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  have := card_biUnion_le_card_mul B (fun x => P.neighborFinset x) 2 (fun a _ => hp.2 a)
  omega

private lemma common_outside (hw : 5 * m < W.card)
    (hd : ∀ x ∈ W, (W \ H.neighborFinset x).card ≤ m)
    (hx : x ∈ W) (hy : y ∈ W) {S : Finset V} (hs : S.card ≤ 3 * m) :
    ∃ z ∈ W, z ∉ S ∧ H.Adj x z ∧ H.Adj y z := by
  let A := W \ H.neighborFinset x
  let B := W \ H.neighborFinset y
  have hlt : (S ∪ (A ∪ B)).card < W.card := by
    have ha : A.card ≤ m := hd x hx
    have hb : B.card ≤ m := hd y hy
    have := card_union_le A B
    have := card_union_le S (A ∪ B)
    omega
  obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp [A, B, hz] at hz'
  exact ⟨z, hz, hz'⟩

private structure Partial (W : Finset V) (x y : V) (P : SimpleGraph V) : Prop where
  forest : IsLinearForest P
  inside : used P ⊆ W
  ends : ∀ v, P.degree v = 1 ↔ v = x ∨ v = y

private lemma Partial.enlarge (hp : Partial W x y P) {a b z : V}
    (hab : P.Adj a b) (hz : z ∈ W) (hu : z ∉ used P) (ha : H.Adj a z) (hb : H.Adj b z)
    (hle : eraseEdge P a b ≤ H) :
    ∃ Q : SimpleGraph V, Partial W x y Q ∧ Q ≤ H ∧ (used P).card < (used Q).card := by
  have hz0 : P.degree z = 0 := Nat.eq_zero_of_not_pos (mt mem_used.mpr hu)
  obtain ⟨Q, hQ, hle', hdeg⟩ := subdivide hp.forest hab hz0 ha hb hle
  have he : used Q = insert z (used P) := by
    ext v
    by_cases h : v = z <;> simp [hdeg, h]
  refine ⟨Q, ⟨hQ, he ▸ insert_subset hz hp.inside, ?_⟩, hle', ?_⟩
  · intro v
    rw [hdeg, ← hp.ends]
    split
    · subst v
      omega
    · rfl
  · rw [he, card_insert_of_notMem hu]
    omega

private lemma empty_degree (h : P = ⊥) (v : V) : P.degree v = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hp
  obtain ⟨w, hw⟩ := (P.degree_pos_iff_exists_adj v).mp hp
  simp [h] at hw

private lemma initial_partial (hw : 5 * m < W.card)
    (hd : ∀ x ∈ W, (W \ H.neighborFinset x).card ≤ m)
    (hx : x ∈ W) (hy : y ∈ W) (hne : x ≠ y) :
    ∃ P : SimpleGraph V, Partial W x y P ∧ P ≤ H := by
  let P := addEdge (⊥ : SimpleGraph V) x y
  have hb : IsLinearForest (⊥ : SimpleGraph V) :=
    ⟨SimpleGraph.isAcyclic_bot, fun v => (empty_degree rfl v).trans_le (Nat.zero_le _)⟩
  have hdeg (v) : P.degree v = increment x y v := by
    unfold P
    rw [degree_increment hne (by simp)]
    rw [empty_degree rfl, zero_add]
  have he : used P = {x, y} := by
    ext v
    rw [mem_used, hdeg, increment]
    split <;> simp_all only [mem_insert, mem_singleton, zero_lt_one, lt_self_iff_false]
  have hp : Partial W x y P := by
    refine ⟨hb.addEdge hne (empty_degree rfl x) ((empty_degree rfl y).trans_le (Nat.zero_le _)),
      ?_, fun v => ?_⟩
    · rw [he]
      exact insert_subset hx (singleton_subset_iff.mpr hy)
    · rw [hdeg, increment]
      split <;> simp_all only [zero_ne_one]
  have hxy : P.Adj x y := (addEdge_adj _ _ _ _ _).mpr (.inr ⟨.inl ⟨rfl, rfl⟩, hne⟩)
  have hle : eraseEdge P x y ≤ H := by
    intro a b h
    obtain ⟨h, hn⟩ := (eraseEdge_adj _ _ _ _ _).mp h
    have hh := ((addEdge_adj _ _ _ _ _).mp h).resolve_left (by simp)
    exact False.elim (hn (Sym2.eq_iff.mpr hh.1))
  have hm : 0 < m := by
    have hx' : x ∈ W \ H.neighborFinset x := by simp [hx]
    exact lt_of_lt_of_le (card_pos.mpr ⟨_, hx'⟩) (hd x hx)
  obtain ⟨z, hz, hu, hxz, hyz⟩ := common_outside hw hd hx hy
    (show (used P).card ≤ 3 * m by rw [he, card_pair hne]; omega)
  obtain ⟨Q, hQ, hq, _⟩ := hp.enlarge hxy hz hu hxz hyz hle
  exact ⟨Q, hQ, hq⟩

/-- A spanning x–y path on W as a linear forest on V. -/
theorem spanning_path (hw : 5 * m < W.card)
    (hd : ∀ x ∈ W, (W \ H.neighborFinset x).card ≤ m)
    (hx : x ∈ W) (hy : y ∈ W) (hne : x ≠ y) :
    ∃ P : SimpleGraph V, IsLinearForest P ∧ P ≤ H ∧ P.Reachable x y ∧
      ∀ v, P.degree v = if v ∈ W then (if v = x ∨ v = y then 1 else 2) else 0 := by
  let B := univ.filter fun P : SimpleGraph V => Partial W x y P ∧ P ≤ H
  have hB : B.Nonempty := by
    obtain ⟨P, hp⟩ := initial_partial hw hd hx hy hne
    exact ⟨P, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
  obtain ⟨P, hp, hmax⟩ := exists_max_image B (fun P => (used P).card) hB
  obtain ⟨hP, hle⟩ := (mem_filter.mp hp).2
  have hmax' {a b z} (hab : P.Adj a b) (hz : z ∈ W) (hu : z ∉ used P)
      (ha : H.Adj a z) (hb : H.Adj b z) : False := by
    obtain ⟨Q, hQ, hq, hlt⟩ := hP.enlarge hab hz hu ha hb ((eraseEdge_le _ _ _).trans hle)
    exact hlt.not_ge (hmax Q (mem_filter.mpr ⟨mem_univ _, hQ, hq⟩))
  have hfull : W ⊆ used P := by
    intro z hz
    by_contra hu
    have cover : ∀ a b, P.Adj a b → a ∈ W \ H.neighborFinset z ∨ b ∈ W \ H.neighborFinset z := by
      intro a b hab
      have ha := hP.inside (mem_used.mpr ((P.degree_pos_iff_exists_adj a).mpr ⟨b, hab⟩))
      have hb := hP.inside (mem_used.mpr ((P.degree_pos_iff_exists_adj b).mpr ⟨a, hab.symm⟩))
      simp only [mem_sdiff, ha, hb, true_and, SimpleGraph.mem_neighborFinset]
      by_contra! h
      exact hmax' hab hz hu h.1.symm h.2.symm
    have hs := (cover_by_neighbors hP.forest cover).trans (Nat.mul_le_mul_left 3 (hd z hz))
    have hdx := (hP.ends x).mpr (.inl rfl)
    obtain ⟨b, hb⟩ := (P.degree_pos_iff_exists_adj x).mp (by omega)
    have hbw := hP.inside (mem_used.mpr ((P.degree_pos_iff_exists_adj b).mpr ⟨x, hb.symm⟩))
    obtain ⟨v, hv, hv', hxv, hbv⟩ := common_outside hw hd hx hbw hs
    exact hmax' hb hv hv' hxv hbv
  refine ⟨P, hP.forest, hle, ?_, ?_⟩
  · obtain ⟨v, ⟨hv, hr, hdv⟩, _⟩ := other_endpoint hP.forest ((hP.ends x).mpr (.inl rfl))
    rwa [((hP.ends v).mp hdv).resolve_left hv] at hr
  · intro v
    by_cases hv : v ∈ W
    · rw [if_pos hv]
      split
      · exact (hP.ends v).mpr ‹_›
      · have := mt (hP.ends v).mp ‹_›
        have := mem_used.mp (hfull hv)
        have := hP.forest.2 v
        omega
    · rw [if_neg hv]
      exact Nat.eq_zero_of_not_pos fun h => hv (hP.inside (mem_used.mpr h))

end LinearArboricity.Dense
