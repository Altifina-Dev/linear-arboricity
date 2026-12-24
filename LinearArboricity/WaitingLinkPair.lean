import LinearArboricity.WaitingUniform

/-! Probability and uniqueness of a specified link. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links.Twins
open Sampling LocalLemma

variable {V D : Type*} (W : Twins V D) {u v : V} {a b d : D}

def positive (v : V) (x : W.Choice) (a b : D) :=
  ∃ i : ↥(W.left v), i.val = a ∧ (W.matchTo v (x v i)).val = b

def pair (v : V) (x : W.Choice) (a b : D) :=
  W.positive v x a b ∨ W.positive v x b a

variable {W} {x y : W.Choice}

lemma positive_lr (h : W.positive v x a b) : a ∈ W.left v ∧ b ∈ W.right v := by
  obtain ⟨i,rfl,rfl⟩ := h
  exact ⟨i.property,(W.matchTo v (x v i)).property⟩

lemma positive_only (h : W.positive v x a b) : ¬ W.positive v y b a :=
  fun h' => disjoint_left.mp (W.disjoint v) (positive_lr h).1 (positive_lr h').2

lemma pair_sym (h : W.pair v x a b) : W.pair v x b a := Or.symm h

lemma pair_unique (h : W.pair v x a b) (h' : W.pair v x a d) : b = d := by
  rcases h with h|h <;> rcases h' with h'|h'
  · obtain ⟨i,rfl,rfl⟩ := h
    obtain ⟨j,hj,rfl⟩ := h'
    rw [show j = i from Subtype.ext hj]
  · exact False.elim (disjoint_left.mp (W.disjoint v) (positive_lr h).1 (positive_lr h').2)
  · exact False.elim (disjoint_left.mp (W.disjoint v) (positive_lr h').1 (positive_lr h).2)
  · obtain ⟨i,rfl,rfl⟩ := h
    obtain ⟨j,rfl,hj⟩ := h'
    have hh := (x v).injective ((W.matchTo v).injective (Subtype.ext hj))
    rw [hh]

lemma positive_exists (h : a ∈ W.left v) (x : W.Choice) :
    ∃ b ∈ W.right v, W.pair v x a b :=
  ⟨_,(W.matchTo v (x v ⟨a,h⟩)).property,.inl ⟨⟨a,h⟩,rfl,rfl⟩⟩

lemma negative_exists (h : a ∈ W.right v) (x : W.Choice) :
    ∃ b ∈ W.left v, W.pair v x a b := by
  let i := (x v).symm ((W.matchTo v).symm ⟨a,h⟩)
  exact ⟨i.val,i.property,.inr ⟨i,rfl,by simp [i]⟩⟩

variable [Fintype V] [DecidableEq D]

lemma positive_probability (h : W.positive v x a b) :
    mean (W.law v) (event fun p => W.pair v p a b) = ((W.left v).card : ℝ)⁻¹ := by
  obtain ⟨i,rfl,rfl⟩ := h
  have he (p : W.Choice) :
      W.pair v p i.val (W.matchTo v (x v i)).val ↔ p v i = x v i := by
    constructor
    · intro hh
      obtain ⟨j,hj,he⟩ := hh.resolve_right (positive_only
        (show W.positive v x i.val (W.matchTo v (x v i)).val from ⟨i,rfl,rfl⟩))
      rw [show j = i from Subtype.ext hj] at he
      exact (W.matchTo v).injective (Subtype.ext he)
    · intro hh
      exact .inl ⟨i,rfl,by rw [hh]⟩
  simp only [he]
  exact W.local_mean v i (x v i)

lemma pair_bound (W : Twins V D) (v : V) (a b : D) :
    mean (W.law v) (event fun p => W.pair v p a b) ≤ ((W.left v).card : ℝ)⁻¹ := by
  by_cases hh : ∃ p, W.pair v p a b
  · obtain ⟨p,hp⟩ := hh
    rcases hp with hp|hp
    · exact (positive_probability hp).le
    · have he (p) : W.pair v p a b ↔ W.pair v p b a := ⟨pair_sym,pair_sym⟩
      simp only [he]
      exact (positive_probability hp).le
  · push Not at hh
    simp [event,hh,mean]

end LinearArboricity.Terminal.Links.Twins
