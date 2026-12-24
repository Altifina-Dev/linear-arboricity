import LinearArboricity.DenseFourFinish
import LinearArboricity.FullDenseComponents

/-! Lemma 5.1 for actual unordered pairs, with a path for every pair
and no other components except the prescribed isolated vertices. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.FullDense

universe u

open Dense

variable {V : Type u} [Fintype V] {q : ℕ}

omit [Fintype V] in
lemma weights (M : Fin q → Finset (Sym2 V)) (I : Fin q → Finset V) (x : V) :
    ∑ i, Dense.weight (ends (M i)) (I i) x =
      (univ.filter fun i => x ∈ ends (M i)).card + 2 * (univ.filter fun i => x ∈ I i).card := by
  simp only [Dense.weight,sum_add_distrib,← mul_sum]
  simp

lemma full_degree (G : SimpleGraph V) (x : V) : degIn G univ x = G.degree x := by
  simp [degIn]

lemma full_graph (G : SimpleGraph V) : Dense.interior G univ = G := by
  ext
  simp [Dense.interior]

lemma request (F : SimpleGraph V) (M : Finset (Sym2 V)) (I : Finset V)
    (hf : IsLinearForest F) (hp : Pairs M) (hi : Disjoint (ends M) I)
    (hd : ∀ x, F.degree x + Dense.weight (ends M) I x = 2)
    (hr : ∀ x y, s(x,y) ∈ M → F.Reachable x y) :
    (∀ x, F.degree x = 0 ↔ x ∈ I) ∧
    ∃ φ : ↥M ≃ Live F, ∀ e, ∃ x y, e.val = s(x,y) ∧ WholePath F x y (φ e).val := by
  have he (x : V) : (F.degree x = 0 ↔ x ∈ I) ∧ (F.degree x = 1 ↔ x ∈ ends M) := by
    have hh := hd x
    unfold Dense.weight at hh
    by_cases h : x ∈ I
    · have h' := disjoint_right.mp hi h
      simp [h,h'] at hh ⊢
      omega
    by_cases h' : x ∈ ends M <;> simp [h,h'] at hh ⊢ <;> omega
  exact ⟨fun x => (he x).1,components hf hp (fun x => (he x).2) hr⟩

/-- Lemma 5.1. The degree equation is written additively to use natural numbers. -/
theorem layouts :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (H : SimpleGraph V)
      (q : ℕ), N ≤ Fintype.card V → 0 < q →
      (∀ x, (1-η₀) * Fintype.card V ≤ (H.degree x : ℝ)) →
      ∀ (M : Fin q → Finset (Sym2 V)) (I : Fin q → Finset V),
      (∀ i, Pairs (M i) ∧ Disjoint (ends (M i)) (I i) ∧
        ((ends (M i) ∪ I i).card:ℝ) ≤ η₀ * Fintype.card V) →
      (∀ x, H.degree x + (univ.filter fun i => x ∈ ends (M i)).card +
        2 * (univ.filter fun i => x ∈ I i).card = 2*q) →
      ∃ F : Fin q → SimpleGraph V, Partitions H F ∧ ∀ i,
        (∀ x, (F i).degree x = 0 ↔ x ∈ I i) ∧
        ∃ φ : ↥(M i) ≃ Live (F i), ∀ e, ∃ x y,
          e.val = s(x,y) ∧ WholePath (F i) x y (φ e).val := by
  obtain ⟨η₀,hη,N,hl⟩ := Dense.layouts.{u}
  refine ⟨η₀,hη,N+1,?_⟩
  intro V _ H q hn hq hm M I he hw
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  choose p hp hmate using fun i => (he i).1.mates
  obtain ⟨F,hF,h⟩ := hl V H univ q (by rw [card_univ]; omega) hq
    (by simpa only [full_degree,card_univ,mem_univ,true_implies] using hm)
    (fun i => ends (M i)) I p
    (fun i => ⟨subset_univ _,subset_univ _,(he i).2.1,(he i).1.present,hp i,
      by rw [card_univ]; exact (he i).2.2⟩)
    (fun x _ => by rw [full_degree,weights,← add_assoc]; exact hw x)
  rw [full_graph] at hF
  refine ⟨F,hF,fun i => request _ _ _ (hF.1 i) (he i).1 (he i).2.1
    (fun x => (h i).1 x (mem_univ _)) ?_⟩
  intro x y he'
  rw [hmate i x y he']
  exact (h i).2 x (in_ends.mpr ⟨_,he'⟩)

end LinearArboricity.FullDense
