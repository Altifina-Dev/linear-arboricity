import LinearArboricity.Simultaneous

/-! Composition of the requirements in one experiment. The bounds a and b
are on expected mass in a single block and at a single input respectively.
No bound on the number of blocks is needed. -/

open Finset
open scoped Classical

namespace LinearArboricity.LocalLemma

universe u

variable {J : Type u} {A : Type*} [Fintype J] [Fintype A]
    {p : J → A → ℝ} {a b c d t : ℝ} {P Q : (J → A) → Prop}

def Batch (p : J → A → ℝ) (P : (J → A) → Prop) (a b t : ℝ) : Prop :=
  ∃ (I K : Type u) (_ : Fintype I) (_ : Fintype K) (g : I → K) (S : I → Finset J)
    (X : I → (J → A) → ℝ),
    (∀ i x, 0 ≤ X i x) ∧
    (∀ i x y, (∀ j ∈ S i, x j = y j) → X i x = X i y) ∧
    (∀ k, ∑ i with g i = k, mean (weight p) (X i) ≤ a) ∧
    (∀ j, ∑ i with j ∈ S i, mean (weight p) (X i) ≤ b) ∧
    (∀ i, ((S i).card : ℝ) ≤ t) ∧
    (∀ x, (∀ k, (∑ i with g i = k, X i x) < 1) → P x)

theorem Batch.choose (h : Batch p P a b t)
    (hp : ∀ j x, 0 ≤ p j x) (ht : ∀ j, ∑ x, p j x = 1)
    (hb : 0 ≤ b) (hd : a + t*b ≤ 1/4) : ∃ x, 0 < weight p x ∧ P x := by
  obtain ⟨I,K,fI,fK,g,S,X,hx,hr,hg,hS,hs,hP⟩ := h
  obtain ⟨x,hw,hgood⟩ := simultaneous hp ht g S X hx hr hg hS
    (fun i => (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hs i) hb)).trans hd)
  exact ⟨x,hw,hP x hgood⟩

theorem Batch.and (h : Batch p P a b t) (h' : Batch p Q c d t) :
    Batch p (fun x => P x ∧ Q x) (max a c) (b+d) t := by
  obtain ⟨I,K,fI,fK,g,S,X,hx,hr,hg,hS,hs,hP⟩ := h
  obtain ⟨I',K',fI',fK',g',S',X',hx',hr',hg',hS',hs',hQ⟩ := h'
  refine ⟨I ⊕ I',K ⊕ K',inferInstance,inferInstance,Sum.map g g',Sum.elim S S',
    Sum.elim X X',?_,?_,?_,?_,?_,?_⟩
  · exact Sum.rec hx hx'
  · exact Sum.rec hr hr'
  · rintro (k | k)
    · simpa [sum_filter,Fintype.sum_sum_type] using (hg k).trans (le_max_left a c)
    · simpa [sum_filter,Fintype.sum_sum_type] using (hg' k).trans (le_max_right a c)
  · intro j
    simpa [sum_filter,Fintype.sum_sum_type] using add_le_add (hS j) (hS' j)
  · exact Sum.rec hs hs'
  · intro x hall
    exact ⟨hP x fun k => by simpa [sum_filter,Fintype.sum_sum_type] using hall (.inl k),
      hQ x fun k => by simpa [sum_filter,Fintype.sum_sum_type] using hall (.inr k)⟩

end LinearArboricity.LocalLemma
