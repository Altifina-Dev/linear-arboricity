import LinearArboricity.WaitingTwins

/-! Uniform independent permutations of the positive positions. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Sampling LocalLemma

variable {V D A : Type*} [Fintype V] [Fintype A]

noncomputable def uniform (_ : A) := (Fintype.card A : ℝ)⁻¹

lemma uniform_pos (a : A) : 0 ≤ uniform a := by unfold uniform; positivity

lemma uniform_sum [Nonempty A] : ∑ a : A, uniform a = 1 := by
  simp [uniform,nsmul_eq_mul,Fintype.card_ne_zero]

lemma same_weight [DecidableEq A] (x y z : A) :
    mean uniform (event fun p : Equiv.Perm A => p x = y) =
      mean uniform (event fun p : Equiv.Perm A => p x = z) := by
  let e : Equiv.Perm A ≃ Equiv.Perm A :=
    ⟨fun p => p.trans (Equiv.swap y z),fun p => p.trans (Equiv.swap y z),
      fun p => by ext; simp, fun p => by ext; simp⟩
  let f := fun p : Equiv.Perm A => uniform p * event (fun q : Equiv.Perm A => q x = z) p
  have he (p : Equiv.Perm A) :
      uniform p * event (fun q : Equiv.Perm A => q x = y) p = f (e p) := by
    have hu : (e p) x = z ↔ p x = y := by
      change Equiv.swap y z (p x) = z ↔ _
      rw [← Equiv.eq_symm_apply]
      simp
    simp [event,uniform,f,hu]
  unfold mean
  simp_rw [he]
  exact Equiv.sum_comp e f

lemma uniform_perm [DecidableEq A] (x y : A) :
    mean uniform (event fun p : Equiv.Perm A => p x = y) = (Fintype.card A : ℝ)⁻¹ := by
  have h : ∑ z : A, mean uniform (event fun p : Equiv.Perm A => p x = z) = 1 := by
    rw [← Cut.mean_sum]
    have he (p : Equiv.Perm A) : ∑ z : A, event (fun q : Equiv.Perm A => q x = z) p = 1 := by
      rw [sum_eq_single_of_mem (p x) (mem_univ _)]
      · simp [event]
      · intro z _ h
        exact if_neg h.symm
    simp_rw [he]
    rw [mean_const uniform_sum]
  have hu := sum_congr (s₁ := (univ : Finset A)) rfl (fun z _ => same_weight x z y)
  rw [hu,sum_const,nsmul_eq_mul,card_univ] at h
  exact eq_inv_of_mul_eq_one_left (by rwa [mul_comm])

namespace Twins

variable (W : Twins V D) [DecidableEq D]

abbrev Choice := ∀ v, Equiv.Perm ↥(W.left v)

noncomputable def law (_ : V) : W.Choice → ℝ :=
  weight (fun _ => uniform)

lemma law_pos (v : V) (x : W.Choice) : 0 ≤ W.law v x :=
  prod_nonneg fun _ _ => uniform_pos _

lemma law_sum (v : V) : ∑ x, W.law v x = 1 :=
  weight_sum (fun _ => uniform_sum)

lemma project {U : V → Type*} [∀ v, Fintype (U v)]
    {p : ∀ v, U v → ℝ} (ht : ∀ v, ∑ a, p v a = 1) (v : V) (f : U v → ℝ) :
    mean (weight p) (fun x => f (x v)) = mean (p v) f := by
  let H := fun (i : V) (q : U i) => p i q * (if h : i = v then f (h ▸ q) else 1)
  have he (x : ∀ i, U i) : weight p x * f (x v) = ∏ j, H j (x j) := by
    unfold H
    rw [prod_mul_distrib]
    apply congrArg (fun z => weight p x * z)
    rw [← mul_prod_erase _ _ (mem_univ v)]
    have hh : ∏ i ∈ univ.erase v, (if h : i = v then f (h ▸ x i) else 1) = 1 := by
      exact prod_eq_one fun i hi => dif_neg (mem_erase.mp hi).1
    rw [hh,mul_one]
    simp
  unfold mean
  simp_rw [he]
  rw [← Fintype.prod_sum H,← mul_prod_erase _ _ (mem_univ v)]
  have hn : ∏ j ∈ univ.erase v, ∑ q, H j q = 1 := by
    refine prod_eq_one fun j hj => ?_
    simp only [H,dif_neg (mem_erase.mp hj).1,mul_one]
    exact ht _
  rw [hn,mul_one]
  simp [H]

lemma local_mean (v : V) (x y : ↥(W.left v)) :
    mean (W.law v) (event fun p : W.Choice => p v x = y) =
      ((W.left v).card : ℝ)⁻¹ := by
  have hh := project (U := fun j => Equiv.Perm ↥(W.left j)) (p := fun _ => uniform)
    (fun _ => uniform_sum) v (event fun p => p x = y)
  have hu := uniform_perm x y
  rw [Fintype.card_coe] at hu
  exact hh.trans hu

end Twins
end LinearArboricity.Terminal.Links
