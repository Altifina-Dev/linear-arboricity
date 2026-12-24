import LinearArboricity.WaitingDirect

/-! Composition of the two kinds of failure bounds in the terminal
split. The weight on a trace is twice its actual probability. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.LocalLemma

universe u

variable {F I : Type u} [Fintype F] [Fintype I] {A : Type*} [Fintype A]
    {p : F → A → ℝ} {a b C : ℝ} {N : ℕ} {P Q : (F → A) → Prop}

omit [Fintype F] in
lemma near_id (S : I → Finset F) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hS : ∀ j, ∑ i with j ∈ S i, w i ≤ C) (i : I) :
    ∑ k ∈ near id S i, w k ≤ w i + (S i).card * C := by
  apply le_trans (b := (∑ k with k = i, w k) + ∑ j ∈ S i, ∑ k with j ∈ S k, w k)
  · simp only [near,id_eq,sum_filter]
    rw [sum_comm (s := S i),← sum_add_distrib]
    apply sum_le_sum
    intro k _
    have hpos (j : F) (_ : j ∈ S i) : 0 ≤ if j ∈ S k then w k else 0 := by
      split <;> simp [hw]
    by_cases h : k = i
    · rw [if_pos (.inl h),if_pos h]
      exact le_add_of_nonneg_right (sum_nonneg hpos)
    simp only [h, false_or,if_false,zero_add]
    split
    · rename_i hn
      obtain ⟨j,hj,hji⟩ := not_disjoint_iff.mp hn
      simpa only [if_pos hj] using single_le_sum hpos hji
    · exact sum_nonneg hpos
  · exact add_le_add (by simp [sum_filter]) (by simpa using sum_le_sum (s := S i) (fun j _ => hS j))

def Weighted (p : F → A → ℝ) (P : (F → A) → Prop) (b C : ℝ) : Prop :=
  ∃ (I : Type u) (_ : Fintype I) (S : I → Finset F)
    (X : I → (F → A) → ℝ) (w : I → ℝ),
    (∀ i x, 0 ≤ X i x) ∧
    (∀ i x y, (∀ j ∈ S i, x j = y j) → X i x = X i y) ∧
    (∀ i, 0 ≤ w i ∧ w i ≤ 1/2) ∧
    (∀ i, mean (weight p) (X i) ≤ w i * exp (-2*(w i + (S i).card*C))) ∧
    (∀ j, ∑ i with j ∈ S i, w i ≤ b) ∧
    (∀ x, (∀ i, X i x < 1) → P x)

theorem Weighted.choose (h : Weighted p P b C)
    (hp : ∀ j x, 0 ≤ p j x) (ht : ∀ j, ∑ x, p j x = 1)
    (hb : b ≤ C) : ∃ x, 0 < weight p x ∧ P x := by
  obtain ⟨I,_,S,X,w,hx,hr,hw,hrow,hcol,hP⟩ := h
  have hw' (i) : 0 ≤ w i ∧ w i < 1 := ⟨(hw i).1, (hw i).2.trans_lt (by norm_num)⟩
  have he (i) : mean (weight p) (X i) ≤ w i * ∏ j ∈ near id S i, (1 - w j) := by
    refine (hrow i).trans (mul_le_mul_of_nonneg_left (le_trans ?_
      (exponential_complement hw _)) (hw i).1)
    have hu := near_id S (fun j => (hw j).1) (fun j => (hcol j).trans hb) i
    exact Real.exp_le_exp.mpr (by linarith only [hu])
  obtain ⟨x, hpos, hs⟩ := independent_inputs id p hp ht X hx S hr (near id S)
    (fun _ _ h e => (h e).elim)
    (fun i k _ h => of_not_not fun h' => h (mem_filter.mpr ⟨mem_univ _, .inr h'⟩))
    w hw' he
  exact ⟨x, hpos, hP x (fun i => by simpa [sum_filter] using hs i)⟩

theorem Weighted.and (h : Weighted p P a C) (h' : Weighted p Q b C) :
    Weighted p (fun x => P x ∧ Q x) (a+b) C := by
  obtain ⟨I,_,S,X,w,hx,hr,hw,hrow,hcol,hP⟩ := h
  obtain ⟨J,_,T,Y,v,hy,hu,hv,ht,hc,hQ⟩ := h'
  refine ⟨I ⊕ J,inferInstance,Sum.elim S T,Sum.elim X Y,Sum.elim w v,Sum.rec hx hy,
    Sum.rec hr hu,Sum.rec hw hv,Sum.rec hrow ht,?_,?_⟩
  · intro j
    simpa [sum_filter,Fintype.sum_sum_type] using add_le_add (hcol j) (hc j)
  · intro x hall
    exact ⟨hP x fun i => hall (.inl i),hQ x fun j => hall (.inr j)⟩

end LinearArboricity.LocalLemma
