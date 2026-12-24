import LinearArboricity.FullProtectSide

/-! Side losses are additive before normalization. Thus a bound
for the pairs of colors implies the same bound for every union of
pairs, including every group of the terminal splitting tree. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Scale Payment

universe u

variable {V J I W : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype W]
    {E : Type*} {T : J → I → V → Finset E} {name : E → W} {bit : E → Bool}
    {x : W → Bool} {N k q t : ℝ} {d K n : ℕ} {D : J → Task V K} {X : Finset V}
    {A : J → I → V → ℕ} {B : J → I × Bool → V → ℕ}

open Body Waiting

variable {M : J → V → ℕ} {r : ℕ}

def SideLoss (D : J → Task V K) (A : J → I → V → ℕ) (X : Finset V) (d : ℕ) :=
  ∀ j i (Y : Finset V), Y = (D j).A ∨ Y = (D j).B →
    ∑ v ∈ X ∩ Y, (A j i v:ℝ) ≤ 4/Real.log d^3 * ∑ v ∈ Y, (A j i v:ℝ)

omit [Fintype I] [Fintype V] [Fintype J] in
lemma SideLoss.weighted (h : SideLoss D A X d) (j : J) (Y : Finset V)
    (hy : Y = (D j).A ∨ Y = (D j).B) (U : Finset I) (f : I → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    ∑ v ∈ X ∩ Y, ∑ i ∈ U, f i * A j i v ≤
      4/Real.log d^3 * ∑ v ∈ Y, ∑ i ∈ U, f i * A j i v := by
  rw [sum_comm, sum_comm (s := Y), mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum,← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h j i Y hy) (hf i)

omit [Fintype I] [Fintype J] in
lemma SideLoss.of_protected (hk : 0 < k)
    (loss : ∀ b x, ∑ v ∈ X, onSide D A k b x v ≤
      4/Real.log d^3 * ∑ v, onSide D A k b x v) :
    SideLoss D A X d := by
  intro j i Y hy
  obtain ⟨b,hb⟩ : ∃ b : Bool, (if b then (D j).A else (D j).B) = Y := by
    rcases hy with rfl | rfl
    · exact ⟨true,rfl⟩
    · exact ⟨false,rfl⟩
  have hh := loss b (j,i)
  simp only [onSide,hb,density,← sum_filter] at hh
  have e : X.filter (· ∈ Y) = X ∩ Y := by ext; simp
  have e' : univ.filter (· ∈ Y) = Y := by ext; simp
  rwa [e,e',← Body.sum_div,← Body.sum_div,← mul_div_assoc,
    div_le_div_iff_of_pos_right (by positivity)] at hh

end LinearArboricity.Fragments
