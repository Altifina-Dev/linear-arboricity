import LinearArboricity.WaitingTags

/-! Neighborhood measures give estimates for the blocked vertices incident
to any tracked graph. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Protect

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {J : Type*}
    {d K : ℕ} {F : I → SimpleGraph V} {R : I → V → ℝ}
    {S : Finset J} {X : J → Finset V} {C : ℝ}

noncomputable def indicator (A : Finset V) (x : V) : ℝ := if x ∈ A then 1 else 0

noncomputable def neighborhoods (F : I → SimpleGraph V) (i : I × V) :=
  indicator ((F i.1).neighborFinset i.2)

omit [Fintype V] in
lemma indicator_sum (A B : Finset V) :
    ∑ v ∈ B, indicator A v = ((A ∩ B).card : ℝ) := by
  have he : B.filter (fun v => v ∈ A) = A ∩ B := by ext; simp [and_comm]
  unfold indicator
  rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_one]

omit [Fintype I] in
lemma neighbor_sum (F : I → SimpleGraph V) (i : I) (v : V) (Y : Finset V) :
    ∑ w ∈ Y, neighborhoods F (i,v) w = (degIn (F i) Y v : ℝ) :=
  indicator_sum _ _

lemma protect_neighbors (h : ∀ i v, ((F i).degree v : ℝ) ≤ R i v)
    (hl : ∀ i v, log d ^ 12 ≤ R i v)
    (hu : ∀ w, ∑ i, (F i).degree w ≤ d ^ K) :
    Measures (neighborhoods F) (Function.uncurry R) K d := by
  refine ⟨?_, ?_, fun i => hl i.1 i.2, ?_⟩
  · intro i v
    unfold neighborhoods indicator
    split <;> norm_num
  · rintro ⟨i, v⟩
    rw [neighbor_sum]
    simpa [degIn] using h i v
  · intro w
    let B i := ((F i).neighborFinset w).image fun x => (i,x)
    have hs : (univ.filter fun a => 0 < neighborhoods F a w) ⊆ univ.biUnion B := by
      rintro ⟨i,v⟩ hv
      have ha : w ∈ (F i).neighborFinset v := by
        by_contra hn
        have := (mem_filter.mp hv).2
        simp [neighborhoods, indicator, hn] at this
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr
        ⟨v, (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp ha).symm, rfl⟩⟩
    exact (card_le_card hs).trans (card_biUnion_le.trans
      ((sum_le_sum (s := univ) (fun i _ => (show (B i).card ≤ (F i).degree w
        from card_image_le))).trans (hu w)))

omit [Fintype I] in
lemma neighbor_total (hd : Transfer.Large K d)
    (hn : (S.card : ℝ) ≤ C * log d ^ 2)
    (h : ∀ i ∈ S, ∀ j, ∑ v ∈ X i, neighborhoods F j v ≤ 2 / log d ^ 3 * Function.uncurry R j)
    (j : I) (v : V) (hr : 0 ≤ R j v) :
    (degIn (F j) (S.biUnion X) v : ℝ) ≤ 2 * C / log d * R j v := by
  rw [← neighbor_sum]
  exact Transfer.total_loss hd (fun w => by unfold neighborhoods indicator; split <;> norm_num)
    hr hn (fun i hi => h i hi (j,v))

end LinearArboricity.Protect
