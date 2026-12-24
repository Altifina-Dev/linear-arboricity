import LinearArboricity.WaitingSuffix

/-! Fixing the pairs up to the hidden portion makes both sides
of the passage deterministic, starting from a distinguished visit. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal
open Directions

structure Continuation (V A : Type*) where
  link : V → A → V → V → Prop
  sym : ∀ v a x y, link v a x y → link v a y x
  unique : ∀ v a x y z, link v a x y → link v a x z → y = z

namespace Sequence

variable {V A : Type*} {G : SimpleGraph V} {s : ℕ} {P Q : Sequence G}
    {i k : ℕ} {b : Bool} {π : Continuation V A} {x : V → A}

def paired (P : Sequence G) (π : Continuation V A) (b : Bool) (x : V → A) (i : ℕ) :=
  π.link (P.turn b i) (x (P.turn b i)) (P.turn b (i-1)) (P.turn b (i+1))

def passage (P : Sequence G) (π : Continuation V A) (x : V → A) :=
  ∀ i, 0 < i → i < P.len → P.paired π false x i

lemma paired_at (h : P.passage π x) (hi : 0 < i) (hi' : i < P.len) (b : Bool) :
    P.paired π b x i := by
  cases b
  · exact h i hi hi'
  · obtain hh := h (P.len-i) (by omega) (by omega)
    simp only [paired,turn,Bool.false_eq_true,if_false] at hh
    simp only [paired,turn,if_true,show P.len-(i-1) = P.len-i+1 by omega,
      show P.len-(i+1)=P.len-i-1 by omega]
    exact π.sym _ _ _ _ hh

def visible (P : Sequence G) (π : Continuation V A) (b : Bool) (x : V → A) (s : ℕ) :=
  ∀ i, 0 < i → i+s ≤ P.len → P.paired π b x i

lemma right (hp : P.paired π b x i) (hq : Q.paired π b x i)
    (hi : P.turn b i = Q.turn b i) (he : P.turn b (i-1) = Q.turn b (i-1)) :
    P.turn b (i+1) = Q.turn b (i+1) := by
  unfold paired at hp
  rw [hi,he] at hp
  exact π.unique _ _ _ _ _ hp hq

lemma left (hp : P.paired π b x i) (hq : Q.paired π b x i)
    (hi : P.turn b i = Q.turn b i) (he : P.turn b (i+1) = Q.turn b (i+1)) :
    P.turn b (i-1) = Q.turn b (i-1) := by
  unfold paired at hp
  rw [hi,he] at hp
  exact π.unique _ _ _ _ _ (π.sym _ _ _ _ hp) (π.sym _ _ _ _ hq)

lemma first_known (hp : P.visible π b x s) (hq : Q.visible π b x s)
    (hl : P.len = Q.len) (hs : k+s ≤ P.len)
    (hk : P.turn b k = Q.turn b k) (hk' : P.turn b (k+1) = Q.turn b (k+1)) :
    P.turn b 0 = Q.turn b 0 ∧ P.turn b 1 = Q.turn b 1 := by
  induction k with
  | zero => exact ⟨hk,hk'⟩
  | succ k ih =>
    have hh := left (hp (k+1) (by omega) hs) (hq (k+1) (by omega) (by omega)) hk hk'
    exact ih (by omega) hh hk

lemma all_known (hg : Girth G (2*s)) (hp : P.visible π b x s) (hq : Q.visible π b x s)
    (hl : P.len = Q.len) (ht : P.turn b P.len = Q.turn b Q.len)
    (h0 : P.turn b 0 = Q.turn b 0) (h1 : P.turn b 1 = Q.turn b 1) :
    ∀ i, i ≤ P.len → P.atV i = Q.atV i := by
  apply oriented_eq (b := b) hl
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => exact h0
    | succ i =>
      by_cases h : i = 0
      · exact h ▸ h1
      by_cases h' : i+s ≤ P.len
      · exact right (hp i (by omega) h') (hq i (by omega) (by omega))
          (ih i (by omega) (by omega)) (ih (i-1) (by omega) (by omega))
      · exact suffix_unique hg hl ht (by omega) hi (by omega) (ih i (by omega) (by omega))

end Sequence

end LinearArboricity.Terminal
