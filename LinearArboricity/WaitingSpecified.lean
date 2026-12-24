import LinearArboricity.WaitingPairing

/-! Local requirements on the concealed internal vertices of a suffix. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Sequence
open LocalLemma Sampling

variable {V A : Type*} {G : SimpleGraph V} {s : ℕ} {P : Sequence G}
    {b : Bool} {π : Continuation V A} {x y : V → A} {H : Finset V}

lemma depends (h : ∀ v ∈ P.inside, x v = y v) :
    P.passage π x ↔ P.passage π y := by
  unfold passage paired
  exact forall_congr' fun i => forall_congr' fun hi => forall_congr' fun hi' => by
    rw [h _ (P.internal false hi hi')]

lemma size : P.inside.card ≤ P.len := by
  apply card_image_le.trans
  rw [Nat.card_Ioo]
  omega

lemma one (h : 2 ≤ P.len) : P.inside.Nonempty :=
  ⟨_,P.internal false (i := 1) (by omega) h⟩

def specified (P : Sequence G) (π : Continuation V A) (b : Bool) (v : V) (a : A) :=
  ∀ i, 0 < i → i < P.len → P.turn b i = v → π.link v a (P.turn b (i-1)) (P.turn b (i+1))

lemma revealed (hs : 0 < s) (hh : H ⊆ P.tailPath b s) (h : P.passage π (mix H x y)) :
    P.visible π b x s ∧ ∀ v ∈ H, P.specified π b v (y v) := by
  constructor
  · intro i hi hi'
    have hv : P.turn b i ∉ H := fun he => P.avoids b hi hi' (hh he)
    have ht := paired_at h hi (by omega) b
    simpa only [paired,mix,if_neg hv] using ht
  · intro v hv i hi hi' he
    have ht := paired_at h hi hi' b
    simpa only [paired,he,mix,if_pos hv] using ht

variable [Fintype A] {p : V → A → ℝ} {δ : ℝ} {v : V}

def rare (π : Continuation V A) (p : V → A → ℝ) (δ : ℝ) (v : V) :=
  ∀ u w, mean (p v) (event fun a => π.link v a u w) ≤ δ

lemma test (hp : ∀ v a, 0 ≤ p v a) (hv : v ∈ P.tailPath b s) (hr : rare π p δ v) :
    mean (p v) (event (P.specified π b v)) ≤ δ := by
  obtain ⟨i,hi,he⟩ := mem_image.mp hv
  obtain ⟨hi,hi'⟩ := mem_Ioo.mp hi
  refine le_trans ?_ (hr (P.turn b (i-1)) (P.turn b (i+1)))
  refine mean_le (hp v) fun a => ?_
  by_cases h : P.specified π b v a
  · simp [event,h,h i (by omega) hi' he]
  · rw [event,if_neg h]
    exact event_nn _ _

end LinearArboricity.Terminal.Sequence
