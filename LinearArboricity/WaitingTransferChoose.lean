import LinearArboricity.WaitingTransferTail
import LinearArboricity.WaitingTransferHits

/-! Simultaneous lower bounds for the gain and upper bounds on interval
loss, with disjointness built into the choice of isolated edges. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Transfer
open LocalLemma Sampling

variable {E I J : Type*} [Fintype E] [Fintype I] [Fintype J] {N : E → Finset E}
    {ψ : I → E → ℝ} {S : J → Finset E} {D H t u A : ℝ}

structure Inputs (N : E → Finset E) (ψ : I → E → ℝ) (S : J → Finset E)
    (D H t u A : ℝ) : Prop where
  graph : Neighbors N D
  test : ∀ i, Test (ψ i) D
  large : 100 ≤ H
  pos : 0 ≤ t
  budget : H ^ 2 + 1 ≤ D / 40
  hits : ∀ j, H ^ 2 + 1 / D ^ 2 * exp t * (S j).card ≤ t * u
  capacity : A * (D ^ 2 / 2) ≤ exp (10 * H) / 2
  rows : ∀ i, ((univ.filter fun e => 0 < ψ i e).card : ℝ) ≤ A
  columns : ∀ e, ((univ.filter fun i => 0 < ψ i e).card : ℝ) ≤ A
  hit_rows : ∀ j, ((S j).card : ℝ) ≤ exp (10 * H)
  hit_columns : ∀ e, ((univ.filter fun j => e ∈ S j).card : ℝ) ≤ exp (10 * H) / 2

omit [Fintype E] [Fintype I] [Fintype J] in
lemma union_card {s : Finset I} {f : I → Finset E} {a b : ℝ} (hb : 0 ≤ b)
    (hs : (s.card : ℝ) ≤ a) (hf : ∀ i, ((f i).card : ℝ) ≤ b) :
    ((s.biUnion f).card : ℝ) ≤ a * b := by
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  refine le_trans (sum_le_sum (s := s) fun i _ => hf i) ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs hb

noncomputable def read (N : E → Finset E) (ψ : I → E → ℝ) (S : J → Finset E) :
    I ⊕ J → Finset E := Sum.elim (fun i => trials N (ψ i)) S

lemma Inputs.col (h : Inputs N ψ S D H t u A) (e : E) :
    ((univ.filter fun k => e ∈ read N ψ S k).card : ℝ) ≤ exp (10 * H) := by
  let T := (N e).biUnion (fun f => univ.filter (fun i => 0 < ψ i f))
  let C := univ.filter fun j => e ∈ S j
  have ht : (T.card : ℝ) ≤ exp (10 * H) / 2 := by
    have ha : 0 ≤ A := (Nat.cast_nonneg _).trans (h.columns e)
    refine le_trans (union_card ha (h.graph.card e) h.columns) ?_
    rw [mul_comm]
    exact h.capacity
  have he : (univ.filter fun k => e ∈ read N ψ S k) ⊆ T.image Sum.inl ∪ C.image Sum.inr := by
    intro k hk
    cases k with
    | inl i =>
      obtain ⟨f, hf, he⟩ := mem_biUnion.mp (mem_filter.mp hk).2
      exact mem_union_left _ (mem_image.mpr ⟨i, mem_biUnion.mpr ⟨f, h.graph.symm _ _ he,
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2⟩⟩, rfl⟩)
    | inr j => exact mem_union_right _ (mem_image.mpr
        ⟨j, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩, rfl⟩)
  have hc : (C.card : ℝ) ≤ exp (10 * H) / 2 := h.hit_columns _
  refine le_trans (Nat.cast_le.mpr ((card_le_card he).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)))) ?_
  rw [Nat.cast_add]
  linarith only [ht, hc]

theorem Inputs.separate (h : Inputs N ψ S D H t u A) :
    ∃ B : Finset E, (∀ e ∈ B, ∀ f ∈ B, f ∈ N e → f = e) ∧
      (∀ i, 1 / D ^ 3 ≤ ∑ e ∈ B, ψ i e) ∧ (∀ j, (((S j) ∩ B).card : ℝ) ≤ u) := by
  let bad : I ⊕ J → (E → Bool) → Prop := Sum.elim
    (fun i x => ¬ 1 / D ^ 3 ≤ gain N (ψ i) x) (fun j x => ¬ Transfer.hits (S j) x ≤ u)
  have hr (k) (x y : E → Bool) (he : ∀ e ∈ read N ψ S k, x e = y e) :
      bad k x ↔ bad k y := by
    cases k with
    | inl i => simp only [bad, Sum.elim_inl, h.graph.read (h.test i) x y he]
    | inr j => simp only [bad, Sum.elim_inr, hits_read (S j) x y he]
  have hc (k) : ((read N ψ S k).card : ℝ) ≤ exp (10 * H) := by
    cases k with
    | inl i =>
      refine le_trans (union_card (by positivity) (h.rows i) h.graph.card) ?_
      linarith only [h.capacity, exp_pos (10 * H)]
    | inr j => exact h.hit_rows _
  have hd : 1 ≤ D := by linarith only [h.graph.size]
  have hp : 1 / D ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ hd
  have hh (k) : mean (weight (fun _ : E => coin (1 / D ^ 2)))
      (fun x => if bad k x then 1 else 0) ≤ 2 * exp (-(H ^ 2)) := by
    cases k with
    | inl i =>
      have he : (fun x => if bad (.inl i) x then (1 : ℝ) else 0) =
          (fun x => if ¬ 1 / D ^ 3 ≤ gain N (ψ i) x then 1 else 0) := by
        funext x
        simp [bad]
      rw [he]
      exact h.graph.tail (h.test i) h.budget
    | inr j =>
      have he : (fun x => if bad (.inr j) x then (1 : ℝ) else 0) =
          (fun x => if ¬ Transfer.hits (S j) x ≤ u then 1 else 0) := by
        funext x
        simp [bad]
      rw [he]
      exact hits_tail _ (by positivity) hp h.pos (h.hits j)
  obtain ⟨x, hx⟩ := simultaneous (p := fun _ : E => coin (1 / D ^ 2))
    (fun _ => coin_pos (by positivity) hp) (fun _ => coin_sum _) h.large bad _ hr hc h.col hh
  let B := univ.filter (isolated N x)
  refine ⟨B, ?_, ?_, ?_⟩
  · intro e he f hf hfe
    exact by_contra fun hn => (mem_filter.mp he).2.2 f hfe hn (mem_filter.mp hf).2.1
  · intro i
    unfold B
    rw [sum_filter]
    exact not_not.mp (hx (.inl i))
  · intro j
    have hs : S j ∩ B ⊆ (S j).filter (fun i => x i) := by
      intro i hi
      obtain ⟨hj, hb⟩ := mem_inter.mp hi
      exact mem_filter.mpr ⟨hj, (mem_filter.mp hb).2.1⟩
    exact (Nat.cast_le.mpr (card_le_card hs)).trans (not_not.mp (hx (.inr j)))

end LinearArboricity.Transfer
