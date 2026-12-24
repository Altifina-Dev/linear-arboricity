import LinearArboricity.TurnLocal

/-! A hub contains the tags of one expander in one group, padded
by a single end in the odd case. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

variable (l H R o k)
variable (i : I) (x : V) (b : Bool) (j : J)

theorem at_port :
    atEnd (ends l R k) (wires l H k) (port i j) true =
      (cols l i j).image Sum.inl ∪
        (if (cols l i j).card % 2 = 1 then {extra k i j} else ∅) := by
  ext a
  rcases a with z|⟨j,y,v⟩|⟨j,y,t⟩|⟨m,d⟩
  · split <;> simp [cols,atEnd,mem_wires,valid,extra,ends,port]
  · split <;> simp [atEnd,extra,ends,port,center]
  · split <;> simp [atEnd,extra,ends,port,idle]
  · simp only [atEnd,mem_filter,mem_wires,valid,ends,if_true,port,mem_union,mem_image]
    simp only [Prod.mk.injEq,Option.some.injEq,Sum.inr.injEq,Sum.inl_ne_inr,
      and_false,exists_false]
    by_cases h : m = i ∧ d = j
    · obtain ⟨rfl,rfl⟩ := h
      split <;> simp_all [extra]
    · split <;> simp [h,extra]

theorem port_even :
    ∃ n, Signs.degree (ends l R k) (wires l H k) (port i j) = 2*n := by
  rw [deg_at,hub_empty,at_port]
  have hh : (extra k i j : Dart I V U J k) ∉ (cols l i j).image Sum.inl := by
    simp [extra]
  split
  · rw [card_union_of_disjoint (disjoint_singleton_right.mpr hh),card_singleton,
      card_image_of_injective _ Sum.inl_injective,card_empty]
    exact ⟨(cols l i j).card/2+1,by omega⟩
  · rw [union_empty,card_image_of_injective _ Sum.inl_injective,card_empty]
    exact ⟨(cols l i j).card/2,by omega⟩

end LinearArboricity.Channel.Turn
