import LinearArboricity.TurnBase

/-! Each ordinary vertex has twice the cost in positions, including
the vacancies. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

variable (l H R o k)
variable (i : I) (x : V)

omit [Fintype I] [Fintype J] in
theorem hole_count : (holes l H k i x).card = gaps l H k i x := by
  have he : (holes l H k i x).image Fin.val = range (gaps l H k i x) := by
    ext a
    constructor
    · intro ha
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (mem_filter.mp hz).2
    · intro ha
      have hh := mem_range.mp ha
      exact mem_image.mpr ⟨⟨a,lt_of_lt_of_le hh (Nat.sub_le _ _)⟩,
        mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective,he,card_range]

omit [Fintype I] [Fintype J] [Fintype U] [Fintype V] in
theorem split_count (Z : Finset V) (Y : Finset U) (W : Finset (Fin (2*k))) :
    ((Z.image (actual k i x) ∪ Y.image Sum.inl ∪
      W.image (vacancy k i x) : Finset (Dart I V U J k))).card = Z.card + Y.card + W.card := by
  have ha : Function.Injective (actual k i x : V → Dart I V U J k) := by
    intro y z; simp [actual]
  have hb : Function.Injective (vacancy k i x : Fin (2*k) → Dart I V U J k) := by
    intro y z; simp [vacancy]
  rw [card_union_of_disjoint,card_union_of_disjoint,card_image_of_injective _ ha,
    card_image_of_injective _ Sum.inl_injective,card_image_of_injective _ hb]
  · simp [disjoint_left,actual]
  · simp [disjoint_left,actual,vacancy]

variable {l H R o k}

omit [Fintype I] [Fintype J] in
theorem Suitable.capacity (h : Suitable l H R o k) (i : I) (x : V) :
    (positions l H k i x).card = 2*k := by
  rw [positions,split_count,hole_count,card_neighborFinset_eq_degree]
  exact Nat.add_sub_of_le (h.room i x)

theorem Suitable.base_even (h : Suitable l H R o k) (i : I) (x : V) (b : Bool) :
    ∃ n, Signs.degree (ends l R k) (wires l H k) (base i x b) = 2*n := by
  have hh := h.capacity i x
  have ha : Function.Injective (actual k i x : V → Dart I V U J k) := by
    intro y z; simp [actual]
  rw [← at_both l H R k i x,card_union_of_disjoint (apart l H R k i x),
    h.at_pair,card_image_of_injective _ ha] at hh
  have hu := (h.asks i).size x
  rw [deg_at,left_empty,card_empty,add_zero]
  cases b
  · exact ⟨k-(R i x).card/2,by omega⟩
  · rw [h.at_pair,card_image_of_injective _ ha]
    exact ⟨(R i x).card/2,by omega⟩

end LinearArboricity.Channel.Turn
