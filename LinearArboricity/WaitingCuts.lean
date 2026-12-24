import LinearArboricity.WaitingCrossings

/-! Mark one link in each packed block. The budgets count all
groups together and apply separately to the two sets of marks. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs

variable {V E J : Type*} [Fintype V] [Fintype J] {g : Ends E V} {A S R F T X Y : Finset E}
    {s t : ℕ} {u v w : V} {e f : E} {C : Finset (Finset E)}

omit [Fintype V] in
lemma Packing.mark (p : Packing g S A s C) (hs : 0 < s) (hub : E → J) :
    ∃ B ⊆ S ∩ A, (∀ X ∈ C, ∃ e ∈ X, e ∈ B) ∧
      ∀ j, (B.filter fun e => hub e = j).card ≤
        ⌈(((S ∩ A).filter fun e => hub e = j).card : ℝ) / s⌉₊ := by
  let L (X : ↥C) := (Finset.equivFinOfCardEq (p.size _ X.property)).symm
  let z (q : ↥C × Fin s) := (L q.1 q.2).val
  have he (X : ↥C) (k) : z (X,k) ∈ X.val ∩ A := (L X k).property
  have hi : Function.Injective z := by
    rintro ⟨X,k⟩ ⟨Y,l⟩ h
    have hh : X = Y := Subtype.ext (p.unique X.val X.property Y.val Y.property _
      (mem_inter.mp (he X k)).1 (h.symm ▸ (mem_inter.mp (he Y l)).1))
    subst Y
    exact Prod.ext rfl ((L X).injective (Subtype.ext h))
  have hp : (0 : ℝ) < s := by exact_mod_cast hs
  obtain ⟨a,_,ha⟩ := Balance.balanced_choice (fun _ : ↥C => fun _ : Fin s => 1 / (s : ℝ))
    (fun X k => hub (z (X,k))) (fun _ _ => by positivity) (fun _ => by simp [hp.ne'])
  have hz (q : ↥C × Fin s) : z q ∈ S ∩ A := by
    obtain ⟨hx,h⟩ := mem_inter.mp (he q.1 q.2)
    exact mem_inter.mpr ⟨p.inside _ q.1.property hx,h⟩
  let f := fun X => z (X,a X)
  refine ⟨univ.image f,?_,?_,?_⟩
  · intro e h
    obtain ⟨X,_,rfl⟩ := mem_image.mp h
    exact hz _
  · intro X hX
    let x : ↥C := ⟨X,hX⟩
    exact ⟨_,(mem_inter.mp (he x (a x))).1,mem_image_of_mem f (mem_univ x)⟩
  · intro j
    rw [filter_image]
    refine card_image_le.trans ((ha j).trans (Nat.ceil_mono ?_))
    let H := univ.filter (fun q => hub (z q) = j)
    have hc : H.card ≤ ((S ∩ A).filter fun e => hub e = j).card :=
      card_le_card_of_injOn z (fun q hq => mem_filter.mpr ⟨hz q,(mem_filter.mp hq).2⟩) hi.injOn
    have hm : (∑ X, ∑ _k ∈ univ.filter (fun k : Fin s => hub (z (X,k)) = j), 1 / (s:ℝ)) =
        ∑ _q ∈ H, 1 / (s:ℝ) := by
      simp only [H,sum_filter,Fintype.sum_prod_type]
    rw [hm,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) hp.le

theorem cuts (hd : ∀ v, degree g S v ≤ 2) (hs : 0 < s) (ht : 0 < t)
    (hub : E → J) (A : Finset E) :
    ∃ B ⊆ S, (∀ j, (B.filter fun e => hub e = j).card ≤
        ⌈((S.filter fun e => hub e = j).card : ℝ) / s⌉₊ +
        ⌈(((S ∩ A).filter fun e => hub e = j).card : ℝ) / t⌉₊) ∧
      ∀ X ⊆ S \ B, ∀ v, ConnectedAt g X v → X.card ≤ 6*s ∧ (X ∩ A).card ≤ 6*t := by
  obtain ⟨C,p⟩ := packing g S S hs
  obtain ⟨D,q⟩ := packing g S A ht
  obtain ⟨B,hb,hb',hc⟩ := p.mark hs hub
  obtain ⟨F,hf,hf',hd'⟩ := q.mark ht hub
  rw [inter_self] at hb
  simp only [inter_self] at hc
  refine ⟨B ∪ F,union_subset hb (hf.trans inter_subset_left),?_,?_⟩
  · intro j
    rw [filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add (hc j) (hd' j))
  · intro X hx v hv
    have hs := hx.trans sdiff_subset
    constructor
    · rw [← inter_eq_left.mpr hs]
      apply p.small hd hs hv
      intro Y hy hh
      obtain ⟨e,he,h⟩ := hb' _ hy
      exact (mem_sdiff.mp (hx (hh he))).2 (mem_union_left _ h)
    · apply q.small hd hs hv
      intro Y hy hh
      obtain ⟨e,he,h⟩ := hf' _ hy
      exact (mem_sdiff.mp (hx (hh he))).2 (mem_union_right _ h)

end LinearArboricity.Terminal.Links
