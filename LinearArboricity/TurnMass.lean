import LinearArboricity.TurnRow

/-! At least 49 percent of the cost remains after ignoring both
positions of every prescribed edge. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

variable {S : Finset (Dart I V U J k)} {i : I} {x y : V} {j : J}

variable (c : Component (ends l R k) (wires l H k) S)

include c

theorem plain_degree (hx : x ∈ vertices l R S i) :
    (H i).degree x ≤ degIn (plain (H i) (R i)) (vertices l R S i) x +
      (attached (R i) x).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro y hy
  by_cases hh : y ∈ attached (R i) x
  · exact mem_union_right _ hh
  have hh' : (plain (H i) (R i)).Adj x y := by
    refine ⟨(mem_neighborFinset _ _ _).mp hy,?_⟩
    simpa [attached] using hh
  exact mem_union_left _ (mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hh',closed c hx hh'⟩)

theorem supply (h : Suitable l H R o k) (hk : 200 ≤ (k:ℝ)) (hx : x ∈ vertices l R S i)
    (hh : ¬ Incident (ends l R k) S (idle i)) :
    49/100 * (k:ℝ) ≤ ((degIn (plain (H i) (R i)) (vertices l R S i) x +
      ∑ j ∈ family l R S i, number l j i x : ℕ) : ℝ) := by
  rw [row_mass c hx,Nat.cast_add]
  have hc := (Nat.cast_le (α := ℝ)).mpr (plain_degree c hx)
  have he := congrArg (Nat.cast (R := ℝ)) (filled c h hx hh)
  push_cast at hc he
  linarith only [hc,he,hk,(h.asks i).load x]

end LinearArboricity.Channel.Turn
