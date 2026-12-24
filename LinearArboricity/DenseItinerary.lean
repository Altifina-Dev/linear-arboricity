import LinearArboricity.DenseLayerRoute

/-! A sequence of 22 to 65 internal steps starts in a prescribed
batch and ends ready for the second requested edge. -/

open scoped Classical

namespace LinearArboricity.Dense.Template

variable {j j' : Batch} {x y z : Layer} {n m : ℕ}

lemma changeable (j : Batch) (x : Layer) :
    ∃ y : Layer, x.val % 2 = y.val % 2 ∧ home y ≠ j := by
  let a : Layer := ⟨x.val % 2, by omega⟩
  let b : Layer := ⟨x.val % 2 + 2, by omega⟩
  have hn : home a ≠ home b := by
    simp only [Ne, Fin.ext_iff, home, a, b]
    omega
  by_cases ha : home a = j
  · exact ⟨b, by simp only [b]; omega, fun h => hn (ha.trans h.symm)⟩
  · exact ⟨a, by simp [a], ha⟩

lemma all_layers (h : j ≠ j') (x y : Layer) :
    ∃ k, k ≤ 21 ∧ DoublePath j j' x y k := by
  by_cases hh : x.val % 2 = y.val % 2
  · obtain ⟨k, hk, hp⟩ := same_parity h hh
    exact ⟨k, by omega, hp⟩
  obtain ⟨z, he, hn⟩ := changeable j x
  obtain ⟨k, hk, hp⟩ := same_parity h he
  have hs : (oddStep j' (evenStep j z)).val % 2 = y.val % 2 := by
    simp only [oddStep, evenStep]
    omega
  obtain ⟨l, hl, hq⟩ := same_parity h hs
  exact ⟨k + 1 + l, by omega, (hp.tail (even_valid hn) (odd_valid _ _)).trans hq⟩

def stepBatch (j j' : Batch) (k : ℕ) : Batch := if k % 2 = 0 then j else j'

inductive Itinerary (j j' : Batch) : Layer → Layer → ℕ → Prop
  | nil (x : Layer) : Itinerary j j' x x 0
  | tail {x y z : Layer} {k : ℕ} (p : Itinerary j j' x y k)
      (a : Step (stepBatch j j' k) y z) : Itinerary j j' x z (k + 1)

lemma DoublePath.itinerary (h : DoublePath j j' x y n) :
    Itinerary j j' x y (2 * n) := by
  induction h with
  | nil => exact .nil _
  | @tail y u v k p a b ih =>
    rw [Nat.mul_succ]
    exact (ih.tail (z := u) (by simpa [stepBatch] using a)).tail
      (by simpa [stepBatch] using b)

theorem itinerary (h : j ≠ j') (x y : Layer) {i : Batch} (hi : i = j ∨ i = j') :
    ∃ n, 22 ≤ n ∧ n ≤ 65 ∧ Itinerary j j' x y n ∧ stepBatch j j' n = i := by
  rcases hi with rfl | rfl
  · obtain ⟨k, hk, hp⟩ := all_layers h x y
    exact ⟨2 * (11 + k), by omega, by omega,
      ((double_return _ _ _).trans hp).itinerary, by simp [stepBatch]⟩
  · obtain ⟨k, hk, hp⟩ := all_layers h x (oddStep j y)
    refine ⟨2 * (11 + k) + 1, by omega, by omega,
      (((double_return _ _ _).trans hp).itinerary).tail ?_, ?_⟩
    · simpa [stepBatch] using (odd_valid j y).symm
    · simp [stepBatch]

lemma Itinerary.sequence (h : Itinerary j j' x y n) :
    ∃ s : ℕ → Layer, s 0 = x ∧ s n = y ∧
      ∀ k, k < n → Step (stepBatch j j' k) (s k) (s (k + 1)) := by
  induction h with
  | nil => exact ⟨fun _ => _, rfl, rfl, by simp⟩
  | @tail y z k p a ih =>
    obtain ⟨s, hx, hy, hs⟩ := ih
    refine ⟨Function.update s (k + 1) z, by simp [hx], by simp, ?_⟩
    intro l hl
    by_cases hh : l = k
    · subst l
      rw [Function.update_of_ne (by omega), Function.update_self, hy]
      exact a
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hs l (by omega)

end LinearArboricity.Dense.Template
