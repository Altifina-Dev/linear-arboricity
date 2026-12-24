import LinearArboricity.TurnLocal

/-! The free vertex of each group is even by the degree sum. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

variable {E Y : Type u} [Fintype Y]

omit [Fintype I] in
theorem sum_in_group (S : Finset E) (g : Ends E (I × Y))
    (h : ∀ a ∈ S, (g a false).1 = (g a true).1) (i : I) :
    ∑ y, Signs.degree g S (i,y) = 2 * (S.filter fun a => (g a false).1 = i).card := by
  rw [card_filter,mul_sum]
  unfold Signs.degree
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  have hh := h e he
  cases hf : g e false with
  | mk x y =>
    cases ht : g e true with
    | mk z t =>
      rw [hf,ht] at hh
      change x = z at hh
      subst z
      by_cases hx : x = i
      · subst x
        simp [inc,hf,ht,sum_add_distrib]
      · simp [inc,hf,ht,hx]

omit [Fintype I] in
theorem free_even (S : Finset E) (g : Ends E (I × Option Y))
    (h : ∀ a ∈ S, (g a false).1 = (g a true).1)
    (hu : ∀ i y, ∃ n, Signs.degree g S (i,some y) = 2*n) :
    EvenAt g S := by
  rintro ⟨i,_|y⟩
  · have hh := sum_in_group S g h i
    choose f hf using hu i
    rw [Fintype.sum_option] at hh
    simp_rw [hf,← mul_sum] at hh
    refine ⟨(S.filter fun a => (g a false).1 = i).card - ∑ y, f y,?_⟩
    omega
  · exact hu i y

end LinearArboricity.Channel.Turn
