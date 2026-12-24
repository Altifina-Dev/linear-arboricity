import LinearArboricity.TurnLocal

/-! A midpoint has degree two and enforces the same sign on both darts. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

variable (l H R o k)
variable (i : I) (x y : V) (b : Bool) (j : J) (e : Sym2 V)

theorem at_center :
    atEnd (ends l R k) (wires l H k) (center i s(x,y)) true =
      if (H i).Adj x y then {actual k i x y,actual k i y x} else ∅ := by
  ext a
  by_cases hh : (H i).Adj x y
  · rw [if_pos hh]
    rcases a with z|⟨j,u,v⟩|⟨j,u,t⟩|⟨j,d⟩
    · simp [atEnd,actual,ends,port,center]
    · simp only [atEnd,mem_filter,mem_wires,valid,ends,center,actual,mem_insert,
        mem_singleton,Prod.mk.injEq,Sum.inr.injEq,Sum.inl.injEq,Option.some.injEq,
        if_true,Sym2.eq_iff]
      constructor
      · rintro ⟨_,rfl,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ <;> simp
      · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
        · exact ⟨hh,rfl,Or.inl ⟨rfl,rfl⟩⟩
        · exact ⟨hh.symm,rfl,Or.inr ⟨rfl,rfl⟩⟩
    · simp [atEnd,actual,ends,idle,center]
    · simp [atEnd,actual,ends,port,center]
  · rw [if_neg hh]
    rcases a with z|⟨j,u,v⟩|⟨j,u,t⟩|⟨j,d⟩
    · simp [atEnd,ends,port,center]
    · simp only [atEnd,mem_filter,mem_wires,valid,ends,center,
        Prod.mk.injEq,Sum.inr.injEq,Sum.inl.injEq,Option.some.injEq,notMem_empty,
        if_true,Sym2.eq_iff,iff_false]
      rintro ⟨hu,rfl,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩
      · exact hh hu
      · exact hh hu.symm
    · simp [atEnd,ends,idle,center]
    · simp [atEnd,ends,port,center]

variable {H l R o k i x y}

omit [Fintype V] [Fintype J] [Fintype I] [Fintype U] in
theorem actual_ne (ha : (H i).Adj x y) :
    (actual k i x y : Dart I V U J k) ≠ actual k i y x := by
  simp [actual,ha.ne]

theorem center_even (l : Labels U J I V) (H : I → SimpleGraph V)
    (R : I → V → Finset V) (k : ℕ) (i : I) (e : Sym2 V) :
    ∃ n, Signs.degree (ends l R k) (wires l H k) (center i e) = 2*n := by
  obtain ⟨x,y⟩ := e
  rw [deg_at,right_empty,at_center]
  split
  · rename_i h
    have hh := actual_ne (k := k) (U := U) (J := J) h
    exact ⟨1,by rw [card_insert_of_notMem (mt mem_singleton.mp hh)]; simp⟩
  · exact ⟨0,by simp⟩

end LinearArboricity.Channel.Turn
