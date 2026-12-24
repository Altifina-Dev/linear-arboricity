import LinearArboricity.Batch
import LinearArboricity.WaitingLinearMean

/-! A local lemma with square-root event weights. The permitted size of
the read set can depend on the probability of the individual event. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.LocalLemma

universe u

variable {J : Type u} [Fintype J] {A : Type*} [Fintype A]
    {p : J → A → ℝ} {a b C : ℝ} {P Q : (J → A) → Prop}

lemma exponential_complement {I : Type*} {w : I → ℝ} (h : ∀ i, 0 ≤ w i ∧ w i ≤ 1/2)
    (S : Finset I) : exp (-2 * ∑ i ∈ S, w i) ≤ ∏ i ∈ S, (1 - w i) := by
  rw [mul_sum, Real.exp_sum]
  refine prod_le_prod (fun i _ => (exp_pos _).le) ?_
  intro i _
  rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*w i))
    (show 0 ≤ 1 - w i by linarith only [(h i).2])
  linarith only [he, mul_le_mul_of_nonneg_right (h i).2 (h i).1]

def RootTests (p : J → A → ℝ) (P : (J → A) → Prop) (b C : ℝ) : Prop :=
  ∃ (I : Type u) (_ : Fintype I) (S : I → Finset J)
    (X : I → (J → A) → ℝ) (w : I → ℝ),
    (∀ i x, 0 ≤ X i x) ∧
    (∀ i x y, (∀ j ∈ S i, x j = y j) → X i x = X i y) ∧
    (∀ i, mean (weight p) (X i) ≤ w i ^ 2) ∧
    (∀ i, 0 ≤ w i ∧ w i ≤ 1/2) ∧
    (∀ i, w i ≤ exp (-(1+2*(S i).card*C))) ∧
    (∀ j, ∑ i with j ∈ S i, w i ≤ b) ∧
    (∀ x, (∀ i, X i x < 1) → P x)

theorem RootTests.choose (h : RootTests p P b C)
    (hp : ∀ j x, 0 ≤ p j x) (ht : ∀ j, ∑ x, p j x = 1)
    (hb : b ≤ C) : ∃ x, 0 < weight p x ∧ P x := by
  obtain ⟨I, fI, S, X, w, hx, hr, hprob, hw, hrow, hcol, hP⟩ := h
  have hw' (i) : 0 ≤ w i ∧ w i < 1 := ⟨(hw i).1, (hw i).2.trans_lt (by norm_num)⟩
  have he (i) : mean (weight p) (X i) ≤ w i * ∏ j ∈ near id S i, (1 - w j) := by
    refine (hprob i).trans ?_
    rw [sq]
    refine mul_le_mul_of_nonneg_left ((hrow i).trans (le_trans ?_
      (exponential_complement hw _))) (hw i).1
    have hh (k) : ∑ j with id j = k, w j ≤ 1/2 := by
      simpa [sum_filter] using (hw k).2
    have hu := charge (fun j => (hw j).1) hh (fun j => (hcol j).trans hb) i
    exact Real.exp_le_exp.mpr (by linarith only [hu])
  obtain ⟨x, hpos, hs⟩ := independent_inputs id p hp ht X hx S hr (near id S)
    (fun _ _ h e => (h e).elim)
    (fun i k _ h => of_not_not fun h' => h (mem_filter.mpr ⟨mem_univ _, .inr h'⟩))
    w hw' he
  exact ⟨x, hpos, hP x (fun i => by simpa [sum_filter] using hs i)⟩

theorem RootTests.and (h : RootTests p P a C) (h' : RootTests p Q b C) :
    RootTests p (fun x => P x ∧ Q x) (a+b) C := by
  obtain ⟨I,fI,S,X,w,hx,hr,hm,hw,hrow,hcol,hP⟩ := h
  obtain ⟨I',fI',S',X',w',hx',hr',hm',hw',hrow',hcol',hQ⟩ := h'
  refine ⟨I ⊕ I',inferInstance,Sum.elim S S',Sum.elim X X',Sum.elim w w',
    Sum.rec hx hx',Sum.rec hr hr',Sum.rec hm hm',Sum.rec hw hw',Sum.rec hrow hrow',?_,?_⟩
  · intro j
    simpa [sum_filter,Fintype.sum_sum_type] using add_le_add (hcol j) (hcol' j)
  · intro x hall
    exact ⟨hP x (fun i => hall (.inl i)), hQ x (fun i => hall (.inr i))⟩

end LinearArboricity.LocalLemma
