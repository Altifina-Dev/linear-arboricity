import LinearArboricity.DenseFormal

/-! Coloring all edges meeting the exceptional vertices in v44 §5.
The formal edge of each color may be added to its forest. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense

universe u

variable {V : Type u} [Fintype V] {H : SimpleGraph V} {q m : ℕ} {U X : Finset V}
  {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {p : Fin q → V → V}
  {a : V → V → Fin q}

def touching (H : SimpleGraph V) (X : Finset V) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ (x ∈ X ∨ y ∈ X)
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless _ h := h.1.ne rfl

lemma expand_partition (hf : Matchings (interior H X) F T I)
    (hv : Valid H U T I p) (ha : Assigned X (targets H X) (need F T I) T I a) :
    Partitions (touching H X) (expand H X F a) := by
  have hsub : ∀ i, expand H X F a i ≤ touching H X := by
    intro i x y h
    rcases h with h | ⟨h, hd⟩
    · have he := hf.1.2.1 i h
      exact ⟨he.1, .inl he.2.1⟩
    · exact ⟨h, hd.imp And.left And.left⟩
  refine ⟨fun i => (expand_ready hf hv ha i).linear, hsub, fun x y => ⟨?_, ?_⟩⟩
  · intro h
    have hxy := h.1
    by_cases hx : x ∈ X
    · by_cases hy : y ∈ X
      · simpa only [expand, hx, hy, not_true_eq_false, false_and, and_false, or_false] using
          (hf.1.2.2 x y).mp ⟨hxy, hx, hy⟩
      · have hn (i) : ¬ (F i).Adj x y := fun h' => hy (hf.1.2.1 i h').2.2
        refine ⟨a x y, .inr ⟨hxy, .inl ⟨hx, hy, rfl⟩⟩, fun j hj => ?_⟩
        exact (((hj.resolve_left (hn j)).2.resolve_right (fun h => hy h.1)).2.2).symm
    · have hy := h.2.resolve_left hx
      have hn (i) : ¬ (F i).Adj x y := fun h' => hx (hf.1.2.1 i h').2.1
      refine ⟨a y x, .inr ⟨hxy, .inr ⟨hy, hx, rfl⟩⟩, fun j hj => ?_⟩
      exact (((hj.resolve_left (hn j)).2.resolve_left (fun h => hx h.1)).2.2).symm
  · rintro ⟨i, hi, _⟩
    exact hsub i hi

/-- All conclusions needed before labeling the layers. -/
structure Exceptional (H : SimpleGraph V) (X : Finset V) (T I : Fin q → Finset V)
    (p : Fin q → V → V) (F : Fin q → SimpleGraph V) : Prop where
  partition : Partitions (touching H X) F
  ready : ∀ i, EndsReady (F i) X (T i) (I i)
  formal : ∀ i, ∀ x ∈ T i, ¬ (F i).Adj x (p i x) ∧ IsLinearForest (addEdge (F i) x (p i x))

theorem exceptional_coloring (hv : Valid H U T I p) (hx : X ⊆ U) (hm : X.card ≤ m)
    (hq : 4 * m < q) (hl : ∀ x ∈ U, load T I x ≤ m) (hs : ∀ i, (T i ∪ I i).card ≤ m)
    (hd : ∀ x ∈ X, 8 * m < H.degree x) :
    ∃ F, Exceptional H X T I p F := by
  obtain ⟨J, hj⟩ := match_inside H hm hq (fun x hx' => hl x (hx hx'))
  obtain ⟨a, ha⟩ := assign_targets hj hv hx hm hq hl hs hd
  refine ⟨_, expand_partition hj hv ha, expand_ready hj hv ha, fun i x ht => ?_⟩
  obtain ⟨hy, hne, _⟩ := hv.pairs i x ht
  have he := expand_ready hj hv ha i
  exact ⟨he.no_pair ht hy, he.formal ht hy hne.symm⟩

noncomputable def special (U X : Finset V) (T I : Fin q → Finset V)
    (F : Fin q → SimpleGraph V) (i : Fin q) : Finset V :=
  (U \ X).filter fun v => v ∈ T i ∪ I i ∨ 0 < (F i).degree v

lemma Exceptional.size (h : Exceptional H X T I p F) (U : Finset V) (i : Fin q) :
    (special U X T I F i).card ≤ (T i ∪ I i).card + 2 * X.card := by
  let B := X.biUnion fun x => (F i).neighborFinset x
  have hb : B.card ≤ X.card * 2 :=
    card_biUnion_le_card_mul X (fun x => (F i).neighborFinset x) 2
      (fun x _ => (h.partition.1 i).2 x)
  have he : special U X T I F i ⊆ T i ∪ I i ∪ B := by
    intro v hv
    obtain ⟨hv, hs | hd⟩ := mem_filter.mp hv
    · exact mem_union_left _ hs
    · obtain ⟨x, hx⟩ := ((F i).degree_pos_iff_exists_adj v).mp hd
      have hxin := (h.partition.2.1 i hx).2.resolve_left (mem_sdiff.mp hv).2
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨x, hxin, ((F i).mem_neighborFinset x v).mpr hx.symm⟩)
  have := (card_le_card he).trans (card_union_le _ _)
  omega

lemma Exceptional.per_vertex (h : Exceptional H X T I p F) (U : Finset V)
    {v : V} (hv : v ∉ X) :
    (univ.filter fun i => v ∈ special U X T I F i).card ≤ load T I v + X.card := by
  have he : univ.filter (fun i => v ∈ special U X T I F i) ⊆ forbidden F T I v := by
    intro i hi
    rcases (mem_filter.mp (mem_filter.mp hi).2).2 with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hd : (touching H X).degree v ≤ X.card := by
    refine card_le_card fun w hw => ?_
    exact (((touching H X).mem_neighborFinset v w).mp hw).2.resolve_left hv
  exact ((card_le_card he).trans (card_forbidden h.partition T I v)).trans
    (Nat.add_le_add_left hd _)

end LinearArboricity.Dense
