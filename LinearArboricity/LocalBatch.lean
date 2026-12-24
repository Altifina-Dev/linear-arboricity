import LinearArboricity.TagSites
import LinearArboricity.CutTestTagFailure

/-! A family of cut tests is charged only to the coordinates that
read at least one of its tags. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Sampling LocalLemma

universe u

variable {W : Type u} [Fintype W] {L : Type u} [Fintype L]
    {p : W → Bool → ℝ} {a D N : ℝ} {P : L → (W → Bool) → Prop}
    {X : L → W → Prop}

structure LocalBatch (p : W → Bool → ℝ) (P : (W → Bool) → Prop) (a D : ℝ) (X : W → Prop) where
  E : Type u
  [finite : Fintype E]
  S : E → Finset W
  fail : E → (W → Bool) → Prop
  fee : E → ℝ
  active : ∀ i w, w ∈ S i → X w
  depends : ∀ i x y, (∀ w ∈ S i, x w = y w) → (fail i x ↔ fail i y)
  rare : ∀ i, mean (weight p) (fun x => if fail i x then 1 else 0) ≤ fee i ^ 2
  positive : ∀ i, 0 ≤ fee i
  row : ∀ i, fee i ≤ exp (-(1+2*(S i).card*D))
  total : ∑ i, fee i ≤ a
  result : ∀ x, (∀ i, ¬ fail i x) → P x

attribute [instance] LocalBatch.finite

theorem LocalBatch.all (B : ∀ l, LocalBatch p (P l) a D (X l)) (ha : 0 ≤ a)
    (hd : 0 ≤ D) (hx : ∀ w, ((univ.filter fun l => X l w).card : ℝ) ≤ N) :
    RootTests p (fun x => ∀ l, P l x) (N*a) D := by
  let E := Σ l, (B l).E
  let S := fun i : E => (B i.1).S i.2
  let fee := fun i : E => (B i.1).fee i.2
  let bad := fun (i : E) x => if (B i.1).fail i.2 x then (1 : ℝ) else 0
  refine ⟨E,inferInstance,S,bad,fee,?_,?_,fun i => (B i.1).rare i.2,?_,
    fun i => (B i.1).row i.2,?_,?_⟩
  · intro i x
    unfold bad
    split <;> norm_num
  · intro i x y h
    simp only [bad,(B i.1).depends i.2 x y h]
  · intro i
    refine ⟨(B i.1).positive _, ((B i.1).row _).trans ?_⟩
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) ((B i.1).S i.2).card) hd
    linarith only [this,add_one_le_exp (1 + 2*((B i.1).S i.2).card*D)]
  · intro w
    have hh (l) :
        (∑ i, if w ∈ (B l).S i then (B l).fee i else 0) ≤ if X l w then a else 0 := by
      by_cases h : X l w
      · rw [if_pos h,← sum_filter]
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun i _ _ => (B l).positive i)).trans (B l).total
      · have he (i) : w ∉ (B l).S i := fun hw => h ((B l).active i w hw)
        simp [h,he]
    rw [sum_filter,Fintype.sum_sigma]
    apply (sum_le_sum (s := univ) (fun l _ => hh l)).trans
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hx w) ha
  · intro x hall l
    apply (B l).result x
    intro i hi
    have hh := hall ⟨l,i⟩
    simp [bad,hi] at hh

end LinearArboricity.Fragments
