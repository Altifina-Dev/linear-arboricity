import LinearArboricity.FullExactReindex

/-! The missed labels are counted by the incident controls. Each omitted
edge at a vertex is either excluded by the filter or has a missed label.
This accounts for all unused free edges, including those excluded
because the real path ends belonged to a different expander. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Cut Cut.Draw Body LinearArboricity.Scale Payment Nibble Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {k : ℕ} {V : Type u} [Fintype V] {I Y : Type u} [Fintype Y]
    {M : SimpleGraph V} {R : I → Fin k → Y → Finset V}
    {T : I → Payment.Task Y k} {i : I} {u v : Y} {c : Fin k} {x : V}
    {d n : ℕ} {q t : ℝ} {a : Fin n → I} {l r : Fin n → Y}

variable {Q : I → SimpleGraph Y}

variable {f : V → Bool} {P : Finset (Link V n)} {y : V}

lemma Post.seen (b : Post T M R d q t)
    (hp : P ⊆ triples (retain (candidate M R a l r) f)) (hx : x ∈ R i c u) (hy : y ∈ R i c v) (he : (links P).Adj x y) :
    ∃ j, (j,s(x,y)) ∈ P ∧ a j = i ∧ s(l j,r j) = s(u,v) := by
  obtain ⟨j,hj⟩ := (links_mem hp s(x,y)).mp he
  have hh : (retain (candidate M R a l r) f j).Adj x y := mem_triples.mp (hp hj)
  rcases hh.1.2.2 with ⟨e,h₁,h₂⟩ | ⟨e,h₂,h₁⟩ <;>
    have h₃ := b.unique _ _ _ _ _ _ _ h₁ hx <;>
    have h₄ := b.unique _ _ _ _ _ _ _ h₂ hy <;>
    refine ⟨j,hj,h₃.1,Sym2.eq_iff.mpr ?_⟩
  · exact Or.inl ⟨h₃.2.2,h₄.2.2⟩
  · exact Or.inr ⟨h₄.2.2,h₃.2.2⟩

lemma Lists.skipped_le (h : Lists Q a l r) (b : Post T M R d q t)
    (hp : P ⊆ triples (retain (candidate M R a l r) f)) (hs : ∀ i, Q i ≤ (T i).R)
    (i : I) (u : Y) :
    (skipped P a l r i u).card ≤ (remainder T P R i).degree u := by
  have he : skipped P a l r i u ⊆ incident a l r i u := filter_subset _ _
  rw [← card_neighborFinset_eq_degree,← card_image_of_injOn ((h.inj i u).mono he)]
  refine card_le_card ?_
  intro v hv
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  rw [mem_neighborFinset]
  have hi := he hj
  obtain ⟨h₁,h₂⟩ := at_end hi
  constructor
  · apply hs i
    change s(u,opposite l r u j) ∈ (Q i).edgeSet
    rw [← h₁,← h₂]
    exact h.adj j
  rintro ⟨c,_,_,x,hx,y,hy,hh⟩
  obtain ⟨j',hj',hu,hv⟩ := b.seen hp hx hy hh
  have heq : j = j' := h.unique j j' (h₁.trans hu.symm) (h₂.trans hv.symm)
  exact (mem_filter.mp hj).2 (mem_biUnion.mpr ⟨_,hj',label_mem.mpr heq⟩)

lemma missed_labels_eq (T : I → Payment.Task Y k) (R : I → Fin k → Y → Finset V)
    (a : Fin n → I) (l r : Fin n → Y) (f : V → Bool) (P : Finset (Link V n))
    (i : I) (u : ↥(verts (T i).J)) :
    ((activeControls (controls T R a l r) f ⟨i,.inl u⟩) \ P.biUnion vertices).card =
      (skipped P a l r i u).card := by
  rw [← card_image_of_injective (skipped P a l r i u) (Sum.inl_injective (β := V))]
  congr 1
  ext y
  cases y <;> simp [activeControls,controls,free,skipped]

namespace FilteredMatching

variable (h : FilteredMatching T M R d q t Q a l r f P)
include h

lemma first_subset (b : Post T M R d q t) (i : I) (c : Fin k) : first P R i c ≤ Q i := by
  rintro u v ⟨_,x,hx,y,hy,he⟩
  obtain ⟨j,_,rfl,hj⟩ := b.seen h.subset hx hy he
  change s(u,v) ∈ (Q (a j)).edgeSet
  rw [← hj]
  exact h.adj j

lemma edge_used {j : Fin n} (hj : Sum.inl j ∈ P.biUnion vertices) :
    (Waiting.joined (first P R (a j)) univ).Adj (l j) (r j) := by
  obtain ⟨⟨m,e⟩,he,hj⟩ := mem_biUnion.mp hj
  have heq : j = m := label_mem.mp hj
  subst m
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hh : (retain (candidate M R a l r) f j).Adj x y := mem_triples.mp (h.subset he)
    have hl : (links P).Adj x y := (links_mem h.subset _).mpr ⟨j,he⟩
    rcases hh.1.2.2 with ⟨c,hx,hy⟩ | ⟨c,hy,hx⟩
    · exact ⟨c,mem_univ _,h.distinct j,x,hx,y,hy,hl⟩
    · exact ⟨c,mem_univ _,h.distinct j,y,hy,x,hx,hl.symm⟩

lemma skipped_cover (i : I) (u : Y) :
    (remainder T P R i).neighborFinset u ⊆
      ((T i).R.neighborFinset u \ (Q i).neighborFinset u) ∪
        (skipped P a l r i u).image (opposite l r u) := by
  intro v hv
  rw [mem_neighborFinset] at hv
  by_cases he : v ∈ (Q i).neighborFinset u
  · rw [← h.image] at he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    refine mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,?_⟩,rfl⟩)
    intro hm
    have hu := h.edge_used hm
    obtain ⟨h₁,h₂⟩ := at_end hj
    apply hv.2
    change s(u,opposite l r u j) ∈ (Waiting.joined (first P R i) univ).edgeSet
    rw [← h₁,← h₂]
    exact hu
  · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr hv.1,he⟩)

lemma local_loss (fil : LabelFilter T M R d Q) (s : StageSize d k q)
    (i : I) (u : Y) (hu : u ∈ verts (T i).J) :
    ((remainder T P R i).degree u : ℝ) ≤ 3*q/height d := by
  have hs := h.skipped_cover i u
  rw [← card_neighborFinset_eq_degree]
  refine le_trans (Nat.cast_le.mpr (((card_le_card hs).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_image_le _))) ?_
  rw [Nat.cast_add]
  have hc := h.missed_labels i ⟨u,hu⟩
  rw [missed_labels_eq] at hc
  exact (add_le_add ((fil.removed i u).trans s.removal_cost) hc).trans_eq (by ring)

theorem unused [Fintype I] (fil : LabelFilter T M R d Q)
    (b : Post T M R d q t) (s : StageSize d k q)
    (hc : ∀ u, ((univ.filter fun i ↦ u ∈ verts (T i).J).card : ℝ) ≤ L2 d ^ 12) (u : Y) :
    ∑ i, ((remainder T P R i).degree u : ℝ) ≤ 2 * L4 d ^ (-(1:ℝ)/300) * q := by
  let S := univ.filter fun i ↦ u ∈ verts (T i).J
  have he (i : I) (_ : i ∈ univ) (hi : i ∉ S) : ((remainder T P R i).degree u : ℝ) = 0 := by
    have hu : u ∉ verts (T i).J := fun hv ↦ hi (mem_filter.mpr ⟨mem_univ _,hv⟩)
    have hl : remainder T P R i ≤ (T i).J := fun _ _ he ↦ (b.data i).free he.1
    rw [Nat.eq_zero_of_le_zero ((degree_le_of_le hl).trans (degree_out hu).le),Nat.cast_zero]
  rw [← sum_subset (subset_univ S) he]
  refine le_trans (sum_le_sum (fun i hi ↦ (h.local_loss fil s i u (mem_filter.mp hi).2).trans
    (div_le_div_of_nonneg_right (by linarith only [s.low,s.positive] : 3*q ≤ 5*q) s.pos.le))) ?_
  rw [sum_const,nsmul_eq_mul]
  have hp := s.pos
  have ht := s.positive.trans_le s.low
  exact (mul_le_mul_of_nonneg_right (hc u) (by positivity)).trans s.after_scale

end FilteredMatching
end LinearArboricity.Cycles.StageRanks
