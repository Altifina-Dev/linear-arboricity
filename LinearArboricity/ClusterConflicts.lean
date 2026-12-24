import LinearArboricity.ClusterCount

/-! No further exchange implies a small bound on the number of remaining
candidates centered at one vertex of W, and hence on all conflicts. -/

open scoped Classical
open Finset

namespace LinearArboricity.Cluster
universe u

variable {V : Type u} {d q : ℕ}

lemma directed_cover {X : Finset V} (B : V → V → Prop) {b : ℝ} (hb : 0 ≤ b)
    (hcover : ∀ x ∈ X, ∀ y ∈ X, B x y ∨ B y x)
    (hdeg : ∀ x ∈ X, ((X.filter (B x)).card : ℝ) ≤ b) : (X.card : ℝ) ≤ 2 * b := by
  by_cases hn : X.Nonempty
  · let E := incidences X (fun x => X.filter (B x))
    have hsub : X ×ˢ X ⊆ E ∪ E.image Prod.swap := by
      rintro ⟨x, y⟩ h
      obtain ⟨hx, hy⟩ := mem_product.mp h
      rcases hcover x hx y hy with hxy | hyx
      · exact mem_union_left _ (mem_incidences.mpr ⟨hx, mem_filter.mpr ⟨hy, hxy⟩⟩)
      · exact mem_union_right _ (mem_image.mpr
          ⟨(y, x), mem_incidences.mpr ⟨hy, mem_filter.mpr ⟨hx, hyx⟩⟩, rfl⟩)
    have h1 : X.card * X.card ≤ E.card + E.card := by
      rw [← card_product]
      exact (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_image_le _))
    have h2 : (E.card : ℝ) ≤ X.card * b := by
      rw [show E = incidences X (fun x => X.filter (B x)) by rfl, card_incidences, Nat.cast_sum]
      simpa using sum_le_sum hdeg
    have h3 : (X.card : ℝ) * X.card ≤ E.card + (E.card : ℝ) := by exact_mod_cast h1
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < X.card by exact_mod_cast card_pos.mpr hn)
    linarith only [h2, h3]
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
    positivity

variable [Fintype V] {G : SimpleGraph V} {θ γ ρ : ℝ}
  {S R : Finset (Pair V)} {D : Pair V → Finset V} {s : Pair V → ℕ}
  {M : Pair V → V → Finset V} {P : Pair V} {F : Fin q → SimpleGraph V} {r : Fin q}
  {e : Candidate V q}

set_option maxHeartbeats 600000 in
lemma AfterExchanges.blocked (a : AfterExchanges G S d θ γ D s M R F r)
    (h : Scales θ γ ρ d) (hs : Selection G d θ (θ / 2) ρ S)
    (he : Remaining G S d D M R F r e) :
    let T := (remaining G S d D M R F r).filter fun f => f.center = e.center
    ((T.filter (Blocks F e)).card : ℝ) ≤ 3 * γ * d := by
  intro T
  have ht {f} (hf : f ∈ T) := mem_remaining.mp (mem_filter.mp hf).1
  have inj : Set.InjOn Candidate.leaf (T : Set (Candidate V q)) :=
    fun _ hf _ hg hx => (ht hf).endpoint_unique (ht hg) a hs hx
      ((mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm)
  let A := T.filter fun f => f.part = e.part
  let L := univ.filter fun i => (F i).degree e.leaf ≠ 0
  let O := univ.filter fun i => Odd (cutSize (F i) e.part.1)
  let X := insert e.color (O ∪ L)
  let Y := fun i => T.filter fun f => f.color = i
  have hA : (A.card : ℝ) ≤ γ * d := by
    have hu : A.card ≤ degIn G (D e.part) e.center := by
      refine card_le_card_of_injOn Candidate.leaf ?_
        (inj.mono (show (A : Set (Candidate V q)) ⊆ T from filter_subset _ _))
      intro f hf
      obtain ⟨hf', hp'⟩ := mem_filter.mp hf
      have ha := ht hf'
      have hg := (exterior_adj G S f.leaf f.center).mp (a.partition.2.1 _ ha.adj)
      rw [← (mem_filter.mp hf').2, ← hp']
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hg.1.symm, ha.leaf⟩
    exact (Nat.cast_le.mpr hu).trans (((a.selected _ he.active).light _ he.leaf _
      he.edge).le.trans (min_le_left _ _))
  have hl : L.card ≤ (exterior G S).degree e.leaf := by
    calc
      _ = ∑ _ ∈ L, 1 := by simp
      _ ≤ ∑ i ∈ L, (F i).degree e.leaf :=
        sum_le_sum fun _ hi => Nat.pos_of_ne_zero (mem_filter.mp hi).2
      _ ≤ ∑ i, (F i).degree e.leaf := sum_le_sum_of_subset (subset_univ _)
      _ = _ := (a.partition.degree_eq_sum e.leaf).symm
  have hx : (X.card : ℝ) ≤ 2 * γ ^ 2 * d + 1 := by
    have h1 : X.card ≤ need G S d e.part + (exterior G S).degree e.leaf + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
        (Nat.add_le_add he.deficient.le hl)) _)
    have h2 : (X.card : ℝ) ≤ need G S d e.part + ((exterior G S).degree e.leaf : ℝ) + 1 := by
      exact_mod_cast h1
    linarith only [h2, h.need_bound hs (he.part_mem a), h.core_degree hs (he.part_mem a) (he.core a)]
  have hy : ∀ i ∈ X, ((Y i).card : ℝ) ≤ 2 := by
    intro i _
    have hi : (Y i).card ≤ (F i).degree e.center := by
      refine card_le_card_of_injOn Candidate.leaf ?_
        (inj.mono (show (Y i : Set (Candidate V q)) ⊆ T from filter_subset _ _))
      intro f hf
      obtain ⟨hf', hi'⟩ := mem_filter.mp hf
      rw [← hi', ← (mem_filter.mp hf').2]
      exact ((F f.color).mem_neighborFinset _ _).mpr (ht hf').adj.symm
    exact_mod_cast hi.trans ((a.partition.1 i).2 _)
  have hsub : T.filter (Blocks F e) ⊆ A ∪ X.biUnion Y := by
    intro f hf
    obtain ⟨hf', hb⟩ := mem_filter.mp hf
    rcases hb with hh | hh
    · exact mem_union_left _ (mem_filter.mpr ⟨hf', hh.symm⟩)
    · refine mem_union_right _ (mem_biUnion.mpr ⟨f.color, ?_, mem_filter.mpr ⟨hf', rfl⟩⟩)
      simp only [X, L, O, mem_insert, mem_union, mem_filter, mem_univ, true_and]
      exact hh.imp_left Eq.symm
  have hc : ((T.filter (Blocks F e)).card : ℝ) ≤ A.card + ((X.biUnion Y).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hm := mul_le_mul_of_nonneg_right h.small (mul_nonneg h.positive.le (Nat.cast_nonneg d))
  linarith only [hc, hm, h.additive, hA, hx, card_biUnion_bound X Y 2 hy]

set_option maxHeartbeats 600000 in
lemma AfterExchanges.center_bound (a : AfterExchanges G S d θ γ D s M R F r)
    (h : Scales θ γ ρ d) (hs : Selection G d θ (θ / 2) ρ S)
    (ht : Stuck F (remaining G S d D M R F r)) (w : V) :
    (((remaining G S d D M R F r).filter fun f => f.center = w).card : ℝ) ≤ 6 * γ * d := by
  have hg := h.positive
  rw [show 6 * γ * d = 2 * (3 * γ * d) by ring]
  refine directed_cover (Blocks F) (by positivity) ?_ ?_
  · intro e he f hf
    exact ht e (mem_filter.mp he).1 f (mem_filter.mp hf).1
      ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)
  · intro e he
    obtain ⟨he', rfl⟩ := mem_filter.mp he
    exact a.blocked h hs (mem_remaining.mp he')

set_option maxHeartbeats 600000 in
lemma AfterExchanges.conflict (a : AfterExchanges G S d θ γ D s M R F r)
    (h : Scales θ γ ρ d) (hs : Selection G d θ (θ / 2) ρ S)
    (ht : Stuck F (remaining G S d D M R F r)) (he : e ∈ remaining G S d D M R F r) :
    (((remaining G S d D M R F r).filter (Conflict e)).card : ℝ) ≤ 8 * γ * d := by
  let T := remaining G S d D M R F r
  let A := T.filter fun f => f.center = e.center
  let B := T.filter fun f => f.part = e.part ∧ f.color = e.color
  let C := T.filter fun f => f.leaf = e.leaf
  have he' := mem_remaining.mp he
  have hb : (B.card : ℝ) ≤ 10 * γ ^ 2 * d := by
    have hu : B.card ≤ (incidences (D e.part) fun x => (F e.color).neighborFinset x).card := by
      refine card_le_card_of_injOn (fun f => (f.leaf, f.center)) ?_ ?_
      · intro f hf
        obtain ⟨hf', hp, hi⟩ := mem_filter.mp hf
        have h1 := mem_remaining.mp hf'
        rw [← hp, ← hi]
        exact mem_incidences.mpr ⟨h1.leaf, ((F f.color).mem_neighborFinset _ _).mpr h1.adj⟩
      · intro f hf g hg heq
        exact (mem_remaining.mp (mem_filter.mp hf).1).endpoint_unique
          (mem_remaining.mp (mem_filter.mp hg).1) a hs (Prod.mk.inj heq).1 (Prod.mk.inj heq).2
    rw [card_incidences] at hu
    exact (Nat.cast_le.mpr hu).trans (restricted_le a h he'.active e.color)
  have hc : (C.card : ℝ) ≤ γ ^ 2 * d := by
    have hu : C.card ≤ (exterior G S).degree e.leaf := by
      refine card_le_card_of_injOn Candidate.center ?_ ?_
      · intro f hf
        obtain ⟨hf', hx⟩ := mem_filter.mp hf
        rw [← hx]
        exact ((exterior G S).mem_neighborFinset _ _).mpr
          (a.partition.2.1 _ (mem_remaining.mp hf').adj)
      · intro f hf g hg heq
        exact (mem_remaining.mp (mem_filter.mp hf).1).endpoint_unique
          (mem_remaining.mp (mem_filter.mp hg).1) a hs
          ((mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm) heq
    exact (Nat.cast_le.mpr hu).trans (h.core_degree hs (he'.part_mem a) (he'.core a))
  have hsub : T.filter (Conflict e) ⊆ A ∪ B ∪ C := by
    intro f hf
    obtain ⟨hf', hh⟩ := mem_filter.mp hf
    rcases hh with hh | ⟨hp, hi | hx⟩
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hf', hh.symm⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hf', hp.symm, hi.symm⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hf', hx.symm⟩)
  have hn : (T.filter (Conflict e)).card ≤ A.card + B.card + C.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hu : ((T.filter (Conflict e)).card : ℝ) ≤ A.card + (B.card : ℝ) + C.card := by
    exact_mod_cast hn
  have hm := mul_le_mul_of_nonneg_right h.small (mul_nonneg h.positive.le (Nat.cast_nonneg d))
  have ha : (A.card : ℝ) ≤ 6 * γ * d := a.center_bound h hs ht e.center
  change ((T.filter (Conflict e)).card : ℝ) ≤ _
  linarith only [hu, hm, h.additive, ha, hb, hc]

end LinearArboricity.Cluster
