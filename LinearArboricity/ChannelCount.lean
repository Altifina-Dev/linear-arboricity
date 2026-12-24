import LinearArboricity.ChannelPlan

/-! Exact capacity at a copy is imposed on the edges and the
tags together. -/

open Finset
open scoped Classical

namespace LinearArboricity.Channel
open Fragments Balance Splitting Signs

universe u

variable {V J I U C : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    [Fintype C]

variable (l : Labels U J I V) (a : I → Bool → Sym2 V → V × C)
    {A : I → Finset (Sym2 V)} {f : I → Sym2 V → ℝ}

omit [Fintype C] [Fintype J] in
theorem net_whole (g : Arc V I U → ℝ) (i : I) (v : V) (b : Bool) :
    net (port l a false) (port l a true) g (whole i v b) =
    (if b then -1 else 1) * (tally (Prod.fst ∘ a i b) (fun e => g (.inl (i,e))) v +
      ∑ z ∈ stripe l i v b, g (.inr z)) := by
  rw [net_eq,tally_whole,tally_whole]
  cases b <;> simp

variable {l a} {z : Arc V I U → ℤ} {B : Node V J I C → ℤ}

def mark (z : Arc V I U → ℤ) (x : U) := decide (z (.inr x) = 1)

omit [Fintype C] [Fintype J] in
theorem Plan.mark_sum (h : Plan l a A f z B) (S : Finset U) :
    (∑ x ∈ S, (z (.inr x) : ℝ)) = (piece S (mark z) true).card := by
  rw [Balance.piece,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  rcases h.binary (.inr x) with he|he <;> simp [mark,he]

omit [Fintype C] [Fintype J] [Fintype V] [Fintype I] [Fintype U] in
theorem not_hub {x : Node V J I C} {i : I} {v : V} {b : Bool}
    (h : collect x = whole i v b) : hub x = none := by
  rcases x with ⟨i',⟨v',d,c⟩|⟨j,d⟩⟩
  · rfl
  · simp [collect,whole] at h

omit [Fintype C] [Fintype J] in
theorem Plan.whole_true (h : Plan l a A f z B) (i : I) (v : V) (b : Bool) :
    let E := Balance.fiber (A i) (Prod.fst ∘ a i b) v
    |(((piece E (pick z i) true).card : ℝ) + (piece (stripe l i v b) (mark z) true).card) -
      ((∑ e ∈ E, f i e) + (stripe l i v b).card / 2)| < 1 := by
  have hh := h.total (whole i v b) (fun _ hx => not_hub hx)
  change |net (port l a false) (port l a true) (fun e => (z e : ℝ)) (whole i v b) -
    net (port l a false) (port l a true) (values A f) (whole i v b)| < 1 at hh
  rw [net_whole,net_whole,← mul_sub,abs_mul,h.mark_sum] at hh
  have he : |(if b then (-1:ℝ) else 1)| = 1 := by cases b <;> simp
  rw [he,one_mul] at hh
  change |(tally (Prod.fst ∘ a i b) (fun e => (z (.inl (i,e)) : ℝ)) v + _) -
    (tally (Prod.fst ∘ a i b) (masked (A i) (f i)) v +
      ∑ _x ∈ stripe l i v b, (1:ℝ)/2)| < 1 at hh
  rw [(h.realizes i).tally,tally_mask,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at hh
  exact hh

end LinearArboricity.Channel
