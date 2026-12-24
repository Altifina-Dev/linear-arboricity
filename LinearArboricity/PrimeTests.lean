import LinearArboricity.WaitingTransferChoose
import LinearArboricity.WaitingEvents

/-!
Extra tests in a transfer round of the primed construction. The
older sets can have a much larger overlap than tests from the
current split, so each list of tests receives its own budget.
-/

open Finset Real
open scoped Classical

namespace LinearArboricity.Transfer
open LocalLemma Sampling

universe u

variable {E I J : Type u} [Fintype E] [Fintype I] [Fintype J] {N : E → Finset E}
    {ψ : I → E → ℝ} {S : J → Finset E} {D H t u A : ℝ}

noncomputable def fee (H : ℝ) := exp (-(10*H))

lemma fee_bound (h : 100 ≤ H) : exp (10*H)*exp (-(H^2)/4) ≤ fee H := by
  rw [fee,← Real.exp_add,Real.exp_le_exp]
  nlinarith only [h]

lemma fee_rows {x : ℝ} (h : 100 ≤ H) (hx : x ≤ exp (10*H)) :
    4 * (1 + 2*x*(2*fee H)) ≤ H^2 := by
  have hh : x * fee H ≤ 1 := by
    rw [fee,Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr hx
  nlinarith only [h,hh]

theorem Inputs.separate_with (h : Inputs N ψ S D H t u A)
    {P : (E → Bool) → Prop}
    (hP : RootTests (fun _ : E ↦ coin (1/D^2)) P (fee H) (2*fee H)) :
    ∃ (x : E → Bool) (B : Finset E), P x ∧ (∀ e ∈ B, x e = true) ∧
      (∀ e ∈ B, ∀ f ∈ B, f ∈ N e → f = e) ∧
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
  have ha : RootTests (fun _ : E ↦ coin (1/D^2)) (fun x ↦ ∀ k, ¬ bad k x)
      (fee H) (2*fee H) := by
    refine RootTests.of_events (read N ψ S) bad (fun _ ↦ H^2) hr hh
      (by unfold fee; positivity) (fun k ↦ fee_rows h.large (hc k)) ?_ (fun _ h ↦ h)
    intro e
    exact (total_weight e (h.col e) (fun _ ↦ le_rfl)).trans (fee_bound h.large)
  obtain ⟨x,_,hx,hx'⟩ := (ha.and hP).choose (fun _ ↦ coin_pos (by positivity) hp)
    (fun _ ↦ coin_sum _) (by rw [two_mul])
  let B := univ.filter (isolated N x)
  refine ⟨x,B,hx',fun _ he ↦ (mem_filter.mp he).2.1, ?_, ?_, ?_⟩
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
