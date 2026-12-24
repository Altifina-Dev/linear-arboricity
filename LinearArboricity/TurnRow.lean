import LinearArboricity.TurnComponent

/-! A closed component contains all tags of each incident hub. -/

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

theorem row_col {z : U} (hz : z ∈ rows l i x) :
    x ∈ vertices l R S i ↔ l.col z ∈ family l R S i := by
  obtain ⟨hi,hx⟩ := (mem_filter.mp hz).2
  subst i x
  have hw : (Sum.inl z : Dart I V U J k) ∈ wires l H k := mem_wires.mpr trivial
  constructor
  · intro hx
    have hm := c.closed _ (mem_filter.mp hx).2 _ hw false rfl
    exact mem_filter.mpr ⟨mem_univ _,_,hm,true,rfl⟩
  · intro hj
    have hm := c.closed _ (mem_filter.mp hj).2 _ hw true rfl
    exact mem_filter.mpr ⟨mem_univ _,_,hm,false,rfl⟩

omit c [Fintype I] [Fintype J] [Fintype V] in
theorem number_row (l : Labels U J I V) (j : J) (i : I) (x : V) :
    number l j i x = ((rows l i x).filter (fun z => l.col z = j)).card := by
  rw [number,pile,card_image_of_injective _ Sum.inr_injective]
  congr 1
  ext z
  simp [rows]
  tauto

theorem no_outer (hj : j ∈ family l R S i) (hx : x ∉ vertices l R S i) :
    number l j i x = 0 := by
  rw [number_row,card_eq_zero,eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨hu,rfl⟩ := mem_filter.mp hz
  exact hx ((row_col c hu).mpr hj)

theorem row_mass (hx : x ∈ vertices l R S i) :
    ∑ j ∈ family l R S i, number l j i x = (rows l i x).card := by
  rw [sum_subset (subset_univ (family l R S i)) (f := fun j => number l j i x) (by
    intro j _ hj
    change number l j i x = 0
    rw [number_row,card_eq_zero,eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨hu,rfl⟩ := mem_filter.mp hz
    exact hj ((row_col c hu).mp hx))]
  simp only [number_row,card_filter]
  rw [sum_comm]
  simp

theorem filled (h : Suitable l H R o k) (hx : x ∈ vertices l R S i)
    (hh : ¬ Incident (ends l R k) S (idle i)) :
    (H i).degree x + (rows l i x).card = 2*k := by
  refine (h.room i x).eq_or_lt.resolve_right ?_
  intro hn
  have hp : 0 < 2*k := by omega
  have hw : vacancy k i x ⟨0,hp⟩ ∈ wires l H k :=
    mem_wires.mpr (show 0 < gaps l H k i x from Nat.sub_pos_of_lt hn)
  have he := c.closed _ (mem_filter.mp hx).2 _ hw false rfl
  exact hh ⟨_,he,true,rfl⟩

end LinearArboricity.Channel.Turn
