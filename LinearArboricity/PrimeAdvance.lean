import LinearArboricity.PrimePhase

/-! One simultaneous round of conflict resolution. All groups
share the same old blocked set and the most recent transfers. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Separation Terminal

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m n z : ℕ}
    {G H L M T U : SimpleGraph V} {X Y W Z : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η s : ℝ} {i : Fin 3}
    {J : Type u} [Fintype J] {F D E : J → SimpleGraph V} {f : J → V → Fin 3}

lemma recent_add (h : Recent G Z n) (h' : Recent G Y 1) :
    Recent G (Z ∪ Y) (n+1) := by
  intro x
  rw [inter_union_distrib_left]
  exact (card_union_le _ _).trans ((Nat.add_le_add (h x) (h' x)).trans_eq (by ring))

theorem Books.advance (b : Books G H L M X A μ N s T U (W ∪ Z) F)
    (h : Input G H L M X A μ N d p k η a)
    (hd : Transfer.Large 6 d) (hp : Transfer.Large r p) (hr : 6 ≤ r)
    (hz : z = 2^i.val*(2*n)) (hn : 100 ≤ 2*n)
    (hc : Fintype.card J * (2*n) = k)
    (ht : ∀ j, Track (D j) (E j) (F j) W p z (f j) (2*n) i.val)
    (hy : Recent G Z i.val) :
    ∃ (T' U' : SimpleGraph V) (Z' : Finset V) (C : J × Bool → SimpleGraph V),
      Books G H L M X A μ N (s+2/log p^3) T' U' (W ∪ Z') C ∧
      Fintype.card (J × Bool) * n = k ∧ Recent G Z' (i.val+1) ∧
      ∀ j, Track (D j.1) (E j.1) (C j) W p z (f j.1) n (i.val+1) := by
  let R := fun j => request (F j) (targets (D j) (E j) W p) (f j) i
  have hh (j S) (hS : Tight (F j) (R j) (2*n) S) :=
    (ht j).many hp hz hn ((b.sub j).trans h.ranks.sub) hy hS
  obtain ⟨B,hb,hμ,ho,hb',hs⟩ := b.strike h hd hp hr hh
  choose C hC hC' using fun j => (ht j).divide hz sdiff_le (hs j)
  have he := b.step h (b.eligible h) (clean_mem F _) hb hμ ho hC
  rw [union_assoc] at he
  refine ⟨_,_,_,_,he,?_,recent_add hy hb',fun j => hC' _ j.2⟩
  rw [Fintype.card_prod,Fintype.card_bool,mul_assoc,hc]

end LinearArboricity.Payment.Prime
