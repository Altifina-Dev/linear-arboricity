import LinearArboricity.DenseCursor

/-! Read the alternating layer sequence from the first end until the
last two switches. The color entering from the far end is forced by
the parity of the number of steps. -/

open scoped Classical

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} {U : Finset V} {q n : ℕ} {f : Frame U q n} {ω : Placement n}
    {a b : Change V q} {x y : V}

inductive Connection : Ink n → Ink n → Ink n → Layer → Layer → ℕ → Prop
  | finish {i j : Ink n} {x y z : Layer} :
      Step i.1 x y → Step j.1 z y → Connection i j j x z 2
  | more {i j r : Ink n} {x y z : Layer} {k : ℕ} :
      Step i.1 x y → Connection j i r y z k → Connection i j r x z (k + 1)

def endInk (i j : Ink n) (k : ℕ) := if k % 2 = 0 then j else i

lemma endInk_succ (i j : Ink n) (k : ℕ) : endInk i j (k + 1) = endInk j i k := by
  unfold endInk
  split_ifs <;> first | rfl | omega

lemma batch_succ (i j : Batch) (k : ℕ) : stepBatch i j (k + 1) = stepBatch j i k := by
  unfold stepBatch
  split_ifs <;> first | rfl | omega

lemma connect_sequence {k : ℕ} (i j : Ink n) (hk : 2 ≤ k) (s : ℕ → Layer)
    (hs : ∀ l, l < k → Step (stepBatch i.1 j.1 l) (s l) (s (l + 1))) :
    Connection i j (endInk i j k) (s 0) (s k) k := by
  induction k, hk using Nat.le_induction generalizing i j s with
  | base => exact .finish (hs 0 (by decide)) (hs 1 (by decide)).symm
  | succ k hk ih =>
    rw [endInk_succ]
    refine .more (hs 0 (by omega)) (ih j i (fun l => s (l + 1)) ?_)
    intro l hl
    have hh := hs (l + 1) (by omega)
    rw [batch_succ] at hh
    exact hh

lemma Sequence.connection (h : Sequence f ω a b x y) (hs : SamePair a b)
    (hne : ((f.placed ω).inks a.fromColor).1 ≠ ((f.placed ω).inks a.toColor).1) :
    ∃ k, 22 ≤ k ∧ k ≤ 65 ∧ Connection ((f.placed ω).inks a.toColor)
      ((f.placed ω).inks a.fromColor) ((f.placed ω).inks b.toColor)
      (site f x) (site f y) k := by
  obtain ⟨_, _, k, hk, hu, he, s, h₁, h₂, hh⟩ := h
  have hr : ((f.placed ω).inks b.toColor) = endInk ((f.placed ω).inks a.toColor)
      ((f.placed ω).inks a.fromColor) k := by
    unfold endInk
    unfold stepBatch at he
    rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [← ha] at he
      rw [← hb]
      split
      · rw [if_pos ‹_›] at he
        exact False.elim (hne he.symm)
      · rfl
    · rw [← hb] at he
      rw [← ha]
      split
      · rfl
      · rw [if_neg ‹_›] at he
        exact False.elim (hne he)
  refine ⟨k, hk, hu, ?_⟩
  rw [hr, ← h₁, ← h₂]
  exact connect_sequence _ _ (by omega) s hh

end LinearArboricity.Dense.Template
