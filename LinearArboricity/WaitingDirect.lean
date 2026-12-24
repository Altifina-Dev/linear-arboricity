import LinearArboricity.WaitingTraceCharge

/-! Tests charged by their actual probability. -/

open Finset
open scoped Classical

namespace LinearArboricity.LocalLemma

universe u

variable {F I : Type u} [Fintype F] [Fintype I] {A : Type*} [Fintype A]
    {p : F → A → ℝ} {a b C : ℝ} {N : ℕ} {P Q : (F → A) → Prop}

def DirectTests (p : F → A → ℝ) (P : (F → A) → Prop) (b : ℝ) (N : ℕ) : Prop :=
  ∃ (I : Type u) (_ : Fintype I) (S : I → Finset F) (X : I → (F → A) → ℝ),
    (∀ i x, 0 ≤ X i x) ∧
    (∀ i x y, (∀ j ∈ S i, x j = y j) → X i x = X i y) ∧
    (∀ i, (S i).Nonempty ∧ (S i).card ≤ N) ∧
    (∀ j, ∑ i with j ∈ S i, mean (weight p) (X i) ≤ b) ∧
    (∀ x, (∀ i, X i x < 1) → P x)

lemma DirectTests.batch (h : DirectTests p P b N) (hp : ∀ f a, 0 ≤ p f a) :
    Batch p P b b N := by
  obtain ⟨I,_,S,X,hx,hr,hs,hb,hh⟩ := h
  refine ⟨I,I,inferInstance,inferInstance,id,S,X,hx,hr,?_,hb,
    fun i => Nat.cast_le.mpr (hs i).2,?_⟩
  · intro i
    obtain ⟨j,hj⟩ := (hs i).1
    have hu := single_le_sum (f := fun i => mean (weight p) (X i))
      (s := univ.filter fun i => j ∈ S i)
      (fun i _ => sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun _ _ => hp _ _) (hx i x))
      (mem_filter.mpr ⟨mem_univ i,hj⟩)
    simpa [sum_filter] using hu.trans (hb j)
  · intro x hall
    exact hh x (fun i => by simpa [sum_filter] using hall i)

lemma DirectTests.choose (h : DirectTests p P b N) (hp : ∀ j a, 0 ≤ p j a)
    (ht : ∀ j, ∑ a, p j a = 1) (hb : 0 ≤ b) (hu : b + N*b ≤ 1/4) :
    ∃ x, 0 < weight p x ∧ P x := (h.batch hp).choose hp ht hb hu

lemma DirectTests.and (h : DirectTests p P a N) (h' : DirectTests p Q b N) :
    DirectTests p (fun x => P x ∧ Q x) (a+b) N := by
  obtain ⟨I,_,S,X,hx,hr,hs,hb,hh⟩ := h
  obtain ⟨J,_,T,Y,hy,hu,ht,hc,hq⟩ := h'
  refine ⟨I ⊕ J,inferInstance,Sum.elim S T,Sum.elim X Y,Sum.rec hx hy,Sum.rec hr hu,
    Sum.rec hs ht,?_,?_⟩
  · intro j
    simpa [sum_filter,Fintype.sum_sum_type] using add_le_add (hb j) (hc j)
  · intro x hall
    exact ⟨hh x fun i => hall (.inl i),hq x fun j => hall (.inr j)⟩

end LinearArboricity.LocalLemma
