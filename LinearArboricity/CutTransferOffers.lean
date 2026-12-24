import LinearArboricity.CutTransferAssignment

/-! Encoding a port pair as one candidate for its underlying edge. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut.Assign

open LocalLemma

variable {I J : Type*} [Fintype I] [Fintype J] {X : I → Type*} [∀ i, Fintype (X i)]
    {b t ε γ : ℝ}

abbrev Offer (X : I → Type*) := Σ i, X i × X i

noncomputable def across (i : I) (A B : Finset (X i)) : Finset (Offer X) :=
  ((A ×ˢ Bᶜ) ∪ (Aᶜ ×ˢ B)).image (Sigma.mk i)

variable {tag : Offer X → J} {w : Offer X → ℝ}

def edge (tag : Offer X → J) (x : J → Option (Offer X)) (i : I) (u v : X i) :=
  selected tag x ⟨i,u,v⟩

noncomputable def expected (w : Offer X → ℝ) (i : I) (u v : X i) := w ⟨i,u,v⟩

omit [Fintype I] in
theorem across_sum (w : Offer X → ℝ) (i : I) (A B : Finset (X i)) :
    ∑ k ∈ across i A B, w k =
      crossing (expected w i) (unitSide (X i)) (unitSide (X i)) A B := by
  have hh : Disjoint (A ×ˢ Bᶜ) (Aᶜ ×ˢ B) := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    exact mem_compl.mp (mem_product.mp hq).1 (mem_product.mp hp).1
  have hi : Function.Injective (fun v : X i × X i ↦ (⟨i,v⟩ : Offer X)) :=
    fun a b h ↦ by simpa using h
  rw [across,sum_image hi.injOn,sum_union hh,sum_product,sum_product]
  simp only [crossing,rect,unitSide,level,id_eq,mul_one,one_mul,expected]

omit [Fintype I] [Fintype J] in
theorem across_total (tag : Offer X → J) (x : J → Option (Offer X)) (i : I)
    (A B : Finset (X i)) :
    total tag x (across i A B) =
      crossing (arcs (edge tag x i)) (unitSide (X i)) (unitSide (X i)) A B :=
  across_sum (fun k ↦ if selected tag x k then 1 else 0) i A B

def Accurate (tag : Offer X → J) (w : Offer X → ℝ) (ε : ℝ) (i : I)
    (x : J → Option (Offer X)) :=
  ∀ A B : Finset (X i), Light A B →
    |total tag x (across i A B) - (∑ k ∈ across i A B, w k)| ≤
      ε * ∑ k ∈ across i A B, w k

theorem Law.accurate (h : Law tag w) (i : I)
    (he : Expands (expected w i) (unitSide (X i)) (unitSide (X i)) γ)
    (hp : 0 < ε) (he' : ε ≤ 1) (hb : b ≤ ε^2/16*γ)
    (hh : 2*Fintype.card (X i) * exp (-b) ≤ 1) :
    risk tag w (fun x ↦ ¬ Accurate tag w ε i x) ≤ 8*Fintype.card (X i) * exp (-b) := by
  let E (P : Finset (X i) × Finset (X i)) (x : J → Option (Offer X)) :=
    let S := across i P.1 P.2
    Light P.1 P.2 ∧ ¬ |total tag x S - (∑ k ∈ S, w k)| ≤ ε * (∑ k ∈ S, w k)
  refine (h.union univ E (cost b) ?_ _ ?_).trans (cost_sum _ b hh)
  · rintro ⟨A,B⟩ _
    by_cases hl : Light A B
    swap
    · have h₀ : risk tag w (E (A,B)) = 0 := by simp [risk,mean,E,hl]
      rw [h₀,cost]
      split <;> positivity
    have hu : A.card + B.card ≤ Aᶜ.card + Bᶜ.card := by
      rw [card_compl,card_compl]
      have := hl.2
      omega
    have hg : γ * (A.card + (B.card : ℝ)) ≤ ∑ k ∈ across i A B, w k := by
      rw [across_sum]
      have hh := he A B
      simp only [Cut.total,unitSide,sum_const,nsmul_eq_mul,mul_one] at hh
      rw [min_eq_left (by exact_mod_cast hu)] at hh
      exact hh
    have hn : (A,B) ≠ (∅,∅) := by
      rintro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simp [Light] at hl
    have h₁ := h.bound (across i A B) hp he'
    simp only [E,hl,true_and,cost,if_neg hn]
    refine h₁.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num))
    linarith only [mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ ε^2/16),
      mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ A.card + (B.card : ℝ))]
  · intro x hx
    unfold Accurate at hx
    push_neg at hx
    obtain ⟨A,B,hA,hB⟩ := hx
    exact ⟨(A,B),mem_univ _,hA,not_le.mpr hB⟩

end LinearArboricity.Cut.Assign
