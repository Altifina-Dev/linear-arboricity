import LinearArboricity.CutTestReturnGood

/-! A common random permutation for all the interior return layers. -/

open Finset Real Equiv
open scoped Classical

namespace LinearArboricity.Cut

variable {U I : Type*} [Fintype U] [Fintype I] {E : U → U → Prop} {A : Finset U}
    {r t α β ε γ : ℝ} {n : ℕ}

theorem Directed.choose_return (d : Directed E γ ε r t) (S : I → Finset A)
    (hi : 4 * (Fintype.card I : ℝ) < exp r)
    (he : 3*ε ≤ 1) (ha : 0 < α) (hb' : β ≤ 1) (hl : 1/α ≤ r)
    (h₁ : α ≤ β) (h₂ : β ≤ (1+ε)*α) (ht : 16*r ≤ β^2 * ε^2 * t)
    (hm : ∀ i, α * Fintype.card U = (S i).card) (hn : ∀ i, β * A.card = (S i).card)
    (hx : ∀ v, ((Aᶜ.filter fun u ↦ E u v).card : ℝ) ≤ ε * t)
    (hy : ∀ u, ((Aᶜ.filter fun v ↦ E u v).card : ℝ) ≤ ε * t) :
    ∃ e : Perm A, ∀ i, let T := ((S i).image e).image Subtype.val
      ReturnSide E r t ε ha T ∧ ReturnSide (fun v u ↦ E u v) r t ε ha T := by
  let F (T : Finset A) :=
    returnCost E A r t ε α β T + returnCost (fun v u ↦ E u v) A r t ε α β T
  have hb := ha.trans_le h₁
  have hh (i : I) : ∑ T ∈ powersetCard (S i).card univ, F T ≤
      (Fintype.card A).choose (S i).card * (4 * exp (-r)) := by
    have hc : (S i).card ≤ A.card := by simpa using card_le_univ (S i)
    have h₃ := d.indeg.return_bound d.matrix d.error d.tol ha hb hb' hl ht (hn i) hc
    have h₄ := d.outdeg.return_bound d.dual d.error d.tol ha hb hb' hl ht (hn i) hc
    unfold F
    rw [sum_add_distrib, Fintype.card_coe]
    exact (add_le_add h₃ h₄).trans_eq (by ring)
  have he' : ∑ _i : I, 4 * exp (-r) < 1 := by
    rw [sum_const, nsmul_eq_mul, card_univ, ← mul_assoc, mul_comm _ 4, exp_neg,
      ← div_eq_mul_inv, div_lt_one (exp_pos _)]
    exact hi
  obtain ⟨e, he'⟩ := simultaneous_images S (fun _ ↦ F) (fun _ ↦ 4 * exp (-r)) hh he'
  have he'' : ∑ i, F ((S i).image e) < 1 := by
    convert he' using 1
    congr!
  refine ⟨e, fun i ↦ ?_⟩
  have hu : F ((S i).image e) < 1 := lt_of_le_of_lt (single_le_sum
    (f := fun i ↦ F ((S i).image e)) (fun _ _ ↦ add_nonneg
      (returnCost_nonneg _ _ _ _ _ _ _ _) (returnCost_nonneg _ _ _ _ _ _ _ _)) (mem_univ i)) he''
  have hc : α * Fintype.card U = ((S i).image e).card := by
    rw [card_image_of_injective _ e.injective, hm]
  exact ⟨d.indeg.return_good d.matrix d.error he ha hb' hl h₁ h₂ _ hc hx
      (lt_of_le_of_lt (le_add_of_nonneg_right (returnCost_nonneg _ _ _ _ _ _ _ _)) hu),
    d.outdeg.return_good d.dual d.error he ha hb' hl h₁ h₂ _ hc hy
      (lt_of_le_of_lt (le_add_of_nonneg_left (returnCost_nonneg _ _ _ _ _ _ _ _)) hu)⟩

end LinearArboricity.Cut
