import LinearArboricity.BodyExtract

/-! Running the extraction until the remaining graph is locally sparse. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Body
universe u

variable {V : Type u} [Fintype V] {G H J : SimpleGraph V} {d : ℕ}
    {A B : Finset (SimpleGraph V)}

def aggregate (A : Finset (SimpleGraph V)) : SimpleGraph V where
  Adj x y := ∃ J ∈ A, J.Adj x y
  symm _ _ h := by obtain ⟨J, hj, he⟩ := h; exact ⟨J, hj, he.symm⟩
  loopless _ h := by obtain ⟨_, _, he⟩ := h; exact he.ne rfl

structure Family (G : SimpleGraph V) (d : ℕ) (A : Finset (SimpleGraph V)) : Prop where
  sub : ∀ J ∈ A, J ≤ G
  expander : ∀ J ∈ A, Expander J d
  unique : ∀ J ∈ A, ∀ K ∈ A, ∀ x y, J.Adj x y → K.Adj x y → J = K

structure Bundle (G : SimpleGraph V) (d : ℕ) (A : Finset (SimpleGraph V))
    (H : SimpleGraph V) : Prop where
  family : Family G d A
  sparse : LocalSparse H d
  cover : G = H ⊔ aggregate A
  apart : ∀ J ∈ A, ∀ x y, H.Adj x y → ¬ J.Adj x y

lemma Family.restrict (f : Family G d A) (h : B ⊆ A) : Family G d B :=
  ⟨fun _ hJ => f.sub _ (h hJ), fun _ hJ => f.expander _ (h hJ),
    fun _ hJ _ hK => f.unique _ (h hJ) _ (h hK)⟩

lemma Family.le (f : Family G d A) : aggregate A ≤ G := by
  rintro _ _ ⟨J, hJ, he⟩
  exact f.sub _ hJ he

lemma Family.degree (f : Family G d A) (v : V) :
    (aggregate A).degree v = ∑ J ∈ A, J.degree v := by
  have he : (aggregate A).neighborFinset v = A.biUnion (fun J => J.neighborFinset v) := by
    ext x
    simp [aggregate]
  have hd : (A : Set (SimpleGraph V)).PairwiseDisjoint (fun J => J.neighborFinset v) := by
    intro J hJ K hK hn
    refine disjoint_left.mpr fun x hx hy => hn (f.unique J hJ K hK v x ?_ ?_)
    · exact (mem_neighborFinset _ _ _).mp hx
    · exact (mem_neighborFinset _ _ _).mp hy
  rw [← card_neighborFinset_eq_degree, he, card_biUnion hd]
  rfl

lemma Bundle.insert (b : Bundle (G \ J) d A H) (hj : J ≤ G) (hp : Expander J d) :
    Bundle G d (insert J A) H := by
  have hu : H ≤ G \ J := b.cover.symm ▸ le_sup_left
  refine ⟨⟨?_, ?_, ?_⟩, b.sparse, ?_, ?_⟩
  · intro K hK
    rcases mem_insert.mp hK with rfl | hk
    · exact hj
    · exact fun _ _ he => (b.family.sub K hk he).1
  · intro K hK
    rcases mem_insert.mp hK with rfl | hk
    · exact hp
    · exact b.family.expander K hk
  · intro K hK L hL x y hk hl
    rcases mem_insert.mp hK with rfl | hK' <;> rcases mem_insert.mp hL with rfl | hL'
    · rfl
    · exact ((b.family.sub L hL' hl).2 hk).elim
    · exact ((b.family.sub K hK' hk).2 hl).elim
    · exact b.family.unique _ hK' _ hL' x y hk hl
  · ext x y
    rw [sup_adj]
    constructor
    · intro he
      by_cases h : J.Adj x y
      · exact Or.inr ⟨J, mem_insert_self _ _, h⟩
      have hh : (G \ J).Adj x y := ⟨he, h⟩
      rw [b.cover] at hh
      rcases hh with hh | ⟨K, hK, hh⟩
      · exact Or.inl hh
      · exact Or.inr ⟨K, mem_insert_of_mem hK, hh⟩
    · rintro (he | ⟨K, hK, he⟩)
      · exact (hu he).1
      · rcases mem_insert.mp hK with rfl | hK
        · exact hj he
        · exact (b.family.sub K hK he).1
  · intro K hK x y he
    rcases mem_insert.mp hK with rfl | hK
    · exact (hu he).2
    · exact b.apart _ hK x y he

noncomputable local instance (priority := 2500) adjDec (L : SimpleGraph V) :
    DecidableRel L.Adj := fun _ _ => Classical.propDecidable _

lemma edge_lt {K L : SimpleGraph V} (h : K < L) :
    K.edgeFinset.card < L.edgeFinset.card := card_lt_card (edgeFinset_strict_mono h)

theorem decompose (G : SimpleGraph V) (hd : Ready d) : ∃ A H, Bundle G d A H := by
  suffices ∀ n : ℕ, ∀ L : SimpleGraph V, L.edgeFinset.card < n → ∃ A H, Bundle L d A H from
    this _ G (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro L hn; omega
  | succ n ih =>
    intro L hn
    by_cases h : LocalSparse L d
    · refine ⟨∅, L, ⟨by simp, by simp, by simp⟩, h, ?_, by simp⟩
      ext x y
      simp [aggregate]
    obtain ⟨J, hJ, e⟩ := extract hd h
    obtain ⟨x, hx⟩ := e.ne
    obtain ⟨y, hy⟩ := mem_verts.mp hx
    let M := L \ J
    have hl : M < L := lt_of_le_not_ge (fun _ _ h => h.1)
      (fun h => (h (hJ hy)).2 hy)
    have hc := edge_lt hl
    obtain ⟨A, H, b⟩ := ih M (by omega)
    exact ⟨_, _, b.insert hJ e⟩

lemma LocalSparse.subgraph (h : LocalSparse H d) (hj : J ≤ H) (hw : (verts J).Nonempty)
    (hc : (verts J).card ≤ n0 d) : ∃ v ∈ verts J, (J.degree v : ℝ) < cutoff d := by
  obtain ⟨v, hv, hl⟩ := h _ hw hc
  refine ⟨v, hv, lt_of_le_of_lt ?_ hl⟩
  apply Nat.cast_le.mpr
  rw [← card_neighborFinset_eq_degree]
  apply card_le_card
  intro x hx
  have e := (mem_neighborFinset _ _ _).mp hx
  exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr (hj e), mem_verts.mpr ⟨v, e.symm⟩⟩

end LinearArboricity.Body
