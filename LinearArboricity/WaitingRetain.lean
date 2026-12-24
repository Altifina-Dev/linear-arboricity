import LinearArboricity.WaitingPermitted

/-! The retained vertices of the trial components. Score and defect
requirements are imposed together on a single choice. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Terminal
open LocalLemma Sampling

universe u

variable {V : Type*} {E I L : Type u} [Fintype E] [Fintype I] [Fintype L]
    {F : Finset E} {g : Signs.Ends E V} {b : E → Bool} {m : E → E}
    {p a t u' H N C n : ℝ} {w : I → E → ℝ} {Y : L → Finset V} {U : I → Finset E}

omit [Fintype E] in
lemma fee_columns (hy : ∀ i j v, v ∈ Y i → v ∈ Y j → i = j)
    (g : Signs.Ends E V) (F : Finset E) (b : E → Bool) (m : E → E) (e : E) :
    ((univ.filter fun i => e ∈ feeSet g F b m (Y i)).card : ℝ) ≤ 2 := by
  let T := univ.filter fun i => e ∈ feeSet g F b m (Y i)
  have he (i) (hi : i ∈ T) : ∃ v, v ∈ Y i ∧ v ∈ permits g b m e := by
    obtain ⟨v,hv,hh⟩ := mem_biUnion.mp
      (feeSet_subset _ _ _ _ _ (mem_filter.mp hi).2)
    exact ⟨v,hv,(mem_filter.mp hh).2⟩
  have hh : T.card ≤ (permits g b m e).card := by
    refine le_trans (show T.attach.card = T.card from card_attach).ge (card_le_card_of_injOn (s := T.attach) (t := permits g b m e)
      (fun i => Classical.choose (he i.val i.property)) ?_ ?_)
    · intro i _
      exact (Classical.choose_spec (he i.val i.property)).2
    · intro i _ j _ heq
      refine Subtype.ext (hy _ _ _ (Classical.choose_spec (he i.val i.property)).1 ?_)
      dsimp only at heq
      rw [heq]
      exact (Classical.choose_spec (he j.val j.property)).1
  exact_mod_cast hh.trans (show (permits g b m e).card ≤ 2 from
    (card_insert_le _ _).trans (by simp))

theorem keep_components [Fintype V] (g : Signs.Ends E V)
    (hp : 0 ≤ p) (hp' : p ≤ 1/2) (ht : 0 ≤ t) (hc : 0 ≤ C)
    (hs : ∀ i, ∀ e ∈ U i, |w i e| ≤ 2)
    (hu : ∀ i, u' ≤ p/2 * ∑ e ∈ U i, w i e)
    (hy : ∀ i j v, v ∈ Y i → v ∈ Y j → i = j)
    (hr : ∀ i, ((U i).card : ℝ) ≤ n) (hr' : ∀ i, 3 * ((Y i).card : ℝ) ≤ n)
    (hcol : ∀ e, ((univ.filter fun j => e ∈ U j).card : ℝ) ≤ N)
    (hh : H + t^2/8*(n * (2*2)^2) ≤ t * u')
    (hrow : 4*(1 + 2*n*C) ≤ H) (hcost : 2*N*exp (-H/4) + 2*2*exp (-H/4) ≤ C) :
    ∃ (K : Finset E) (Q : Finset V),
      (∀ i, p/2*(∑ e ∈ U i, w i e) ≤ ∑ e ∈ U i, if e ∈ K then w i e else 0) ∧
      (∀ j, (((Y j) ∩ Q).card : ℝ) ≤ 3*p*(Y j).card + u') ∧
      (∀ X : V → Prop, (∀ e ∉ K, OnSide g X e) → (∃ e, ¬ OnSide g X e) →
        ∃ v ∈ Q, X v) := by
  obtain ⟨F,b,m,h,a,_,ho⟩ := permissions g univ
  let T j := feeSet g F b m (Y j)
  have ht' (j) : ((T j).card : ℝ) ≤ n := by
    refine le_trans ?_ (hr' j)
    rw [mul_comm]
    exact_mod_cast h.fee_card a (Y j)
  have h1 (z : ℝ) (hz : z ≤ n) : H + t^2/8*(z * (2*2)^2) ≤ t * u' :=
    le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hz (sq_nonneg _)) (by positivity))) hh
  have h2 (z : ℝ) (hz : z ≤ n) : 4*(1+2*z*C) ≤ H := by
    linarith only [hrow, mul_le_mul_of_nonneg_right hz hc]
  have h3 := a.batch (B := fun _ => u') hp hp' (by norm_num) hs ht
    (fun i => h1 _ (hr i)) hc (fun i => h2 _ (hr i)) hcol
  have h4 := a.batch (U := T) (B := fun _ => u') (w := fun j => fee g b m (Y j))
    hp hp' (by norm_num : (0 : ℝ) ≤ 2) (fun j e _ => fee_le g b m _ e) ht
    (fun i => h1 _ (ht' i)) hc (fun i => h2 _ (ht' i)) (fee_columns hy _ _ _ _)
  obtain ⟨x, _, h5, h6⟩ := (h3.and h4).choose (fun _ => pair_law_pos hp hp')
    (fun _ => pair_law_sum _) hcost
  let Q := univ.filter fun v => ¬ Disjoint (kept m x) (requests g F b m v)
  refine ⟨kept m x,Q,?_,?_,?_⟩
  · intro i
    change _ ≤ kept_weight m (U i) (w i) x
    linarith only [hu i, (abs_le.mp (h5 i)).1]
  · intro j
    have he : Y j ∩ Q = (Y j).filter fun v => ¬ Disjoint (kept m x) (requests g F b m v) := by
      ext
      simp [Q]
    rw [he]
    exact h.permission_bound a (Y j) hp (h6 j)
  · rintro X hX ⟨e,he⟩
    obtain ⟨v,hv,hh⟩ := ho _ (a.exclude x) X (fun e _ => hX e) ⟨e,mem_univ _,he⟩
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hh⟩,hv⟩

end LinearArboricity.Terminal
