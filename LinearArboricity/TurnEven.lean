import LinearArboricity.TurnSlots
import LinearArboricity.TurnCenter
import LinearArboricity.TurnFree
import LinearArboricity.TurnPort

/-! The incidence graph allows a simultaneous signing. At every
vertex outside the hubs, free vertices and transferred midpoints
we need zero discrepancy. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

theorem Suitable.even (h : Suitable l H R o k) : EvenAt (ends l R k) (wires l H k) := by
  apply free_even _ _ (fun a _ => ends_group l R k a)
  rintro i (⟨x,b⟩|e|j)
  · exact h.base_even i x b
  · exact center_even l H R k i e
  · exact port_even l H R k i j

omit [Fintype V] in
theorem value_card (A : Finset V) (w : V → Bool) (t : Bool) :
    2*((Balance.piece A w t).card:ℤ) = A.card + value t * ∑ e ∈ A, value (w e) := by
  have hh : (A.card:ℤ) = ∑ _e ∈ A, (1:ℤ) := by simp
  rw [Balance.piece,card_filter,Nat.cast_sum,mul_sum,hh,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun e _ => by cases w e <;> cases t <;> simp [value]

variable {f : Dart I V U J k → Bool} {M : Finset (Sym2 V)}

def Exact (l : Labels U J I V) (H : I → SimpleGraph V) (R : I → V → Finset V)
    (o : I → V → V → Bool) (k : ℕ) (M : Finset (Sym2 V)) (f : Dart I V U J k → Bool) :=
  ∀ (v : Point I V J), flagHub v = none → (∀ i e, v = center i e → e ∉ M) →
    ∑ a ∈ wires l H k, contribution (ends l R k) (coeff l o k) v a (f a) = 0

theorem Exact.same (h : Exact l H R o k M f) (s : Suitable l H R o k) (i : I) (x y : V)
    (ha : (H i).Adj x y) (hm : s(x,y) ∉ M) :
    f (actual k i x y) = f (actual k i y x) := by
  have hh := h (center i s(x,y)) rfl (by
    intro j e he
    simp [center] at he
    rwa [← he.2])
  have hn := actual_ne (k := k) (U := U) (J := J) ha
  rw [sum_at,right_empty,sum_empty,zero_add,at_center,if_pos ha,
    sum_insert (mt mem_singleton.mp hn),sum_singleton] at hh
  have he : coeff l o k (actual k i x y) true = !coeff l o k (actual k i y x) true :=
    s.oriented i x y ha
  rw [he] at hh
  cases h₀ : coeff l o k (actual k i y x) true <;>
    cases h₁ : f (actual k i x y) <;> cases h₂ : f (actual k i y x) <;>
    simp [h₀,h₁,h₂,value] at hh ⊢

end LinearArboricity.Channel.Turn
