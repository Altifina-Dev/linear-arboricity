import LinearArboricity.ChannelCount

/-! The two children can both pay for all their tags within the
capacity of the copy. -/

open Finset
open scoped Classical

namespace LinearArboricity.Channel
open Balance Splitting Signs

universe u

variable {V J I U C : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    [Fintype C]

variable (l : Labels U J I V) (a : I → Bool → Sym2 V → V × C)
    {A : I → Finset (Sym2 V)} {f : I → Sym2 V → ℝ}

variable {l a} {z : Arc V I U → ℤ} {B : Node V J I C → ℤ}

omit [Fintype C] [Fintype J] in
theorem Plan.whole_both (h : Plan l a A f z B) (i : I) (v : V) (b d : Bool) :
    let E := fiber (A i) (Prod.fst ∘ a i b) v
    |(((piece E (pick z i) d).card : ℝ) + (piece (stripe l i v b) (mark z) d).card) -
      (target E (f i) d + (stripe l i v b).card / 2)| < 1 := by
  cases d
  · let E := fiber (A i) (Prod.fst ∘ a i b) v
    have hh := h.whole_true i v b
    have he : ((piece E (pick z i) false).card : ℝ) + (piece E (pick z i) true).card =
        E.card := by exact_mod_cast piece_count E (pick z i)
    let T := stripe l i v b
    have ht : ((piece T (mark z) false).card : ℝ) + (piece T (mark z) true).card =
        T.card := by exact_mod_cast piece_count T (mark z)
    simp only [Balance.target,Bool.false_eq_true,↓reduceIte] at hh ⊢
    rw [abs_lt] at hh ⊢
    constructor <;> linarith only [hh.1,hh.2,he,ht]
  · exact h.whole_true i v b

omit [Fintype C] [Fintype J] in
theorem Plan.capacity (h : Plan l a A f z B) (i : I) (v : V) (b d : Bool) {k : ℕ}
    (ht : target (fiber (A i) (Prod.fst ∘ a i b) v) (f i) d +
      (stripe l i v b).card / 2 ≤ k) :
    (fiber (piece (A i) (pick z i) d) (Prod.fst ∘ a i b) v).card +
      (piece (stripe l i v b) (mark z) d).card ≤ k := by
  rw [piece_fiber]
  apply Nat.le_of_lt_succ
  rw [← Nat.cast_lt (α := ℝ),Nat.cast_add,Nat.cast_succ]
  linarith only [ht,(abs_lt.mp (h.whole_both i v b d)).2]

end LinearArboricity.Channel
