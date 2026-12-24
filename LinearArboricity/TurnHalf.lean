import LinearArboricity.TurnEven

/-! Decode the zero sums on the ordinary vertices and the
detached pairs. Each child receives half of all positions. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

variable {f : Dart I V U J k → Bool} {M : Finset (Sym2 V)}

theorem Exact.base_sum (h : Exact l H R o k M f) (i : I) (x : V) (b : Bool) :
    ∑ a ∈ atEnd (ends l R k) (wires l H k) (base i x b) false, value (f a) = 0 := by
  have hh := h (base i x b) rfl (by
    intro j e he
    simp [base,center] at he)
  rw [sum_at,left_empty,sum_empty,add_zero] at hh
  have he (a : Dart I V U J k) : coeff l o k a false = true := by
    rcases a with z|⟨j,y,v⟩|⟨j,y,t⟩|⟨j,d⟩ <;> rfl
  simpa only [he,show value true = 1 from rfl,one_mul] using hh

theorem Exact.half (h : Exact l H R o k M f) (s : Suitable l H R o k)
    (i : I) (x : V) (t : Bool) :
    (Balance.piece (positions l H k i x) f t).card = k := by
  have hz : ∑ a ∈ positions l H k i x, value (f a) = 0 := by
    rw [← at_both l H R k i x,sum_union (apart _ _ _ _ _ _),h.base_sum,h.base_sum,add_zero]
  have hh := value_card (positions l H k i x) f t
  rw [hz,s.capacity,mul_zero,add_zero] at hh
  omega

theorem Exact.pair (h : Exact l H R o k M f) (s : Suitable l H R o k)
    (i : I) (x : V) (t : Bool) :
    (Balance.piece (R i x) (fun y => f (actual k i x y)) t).card ≤ 1 := by
  have ha : Function.Injective (actual k i x : V → Dart I V U J k) := by
    intro y z; simp [actual]
  have hz := h.base_sum i x true
  rw [s.at_pair,sum_image ha.injOn] at hz
  have hh := value_card (R i x) (fun y => f (actual k i x y)) t
  rw [hz,mul_zero,add_zero] at hh
  have hu := (s.asks i).size x
  omega

end LinearArboricity.Channel.Turn
