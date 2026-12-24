import LinearArboricity.MarkBill
import LinearArboricity.TurnRoute

/-! Accounting for all marks used by one expander. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

variable (l k)
variable (i : I) (j : J)

noncomputable def portsAt (V I : Type u) [Fintype I] (j : J) : Finset (Point I V J) :=
  univ.image (fun i => port i j)

noncomputable def groupTags (k : ℕ) (j : J) : Finset (Dart I V U J k) :=
  (univ.filter (fun z => l.col z = j)).image Sum.inl ∪ univ.image (fun i => extra k i j)

omit [Fintype V] [Fintype J] in
theorem ports_iff (v : Point I V J) :
    flagHub v = some (some j) ↔ v ∈ portsAt V I j := by
  rcases v with ⟨i,_|(_|e|t)⟩ <;> simp [portsAt,port,flagHub,eq_comm]

variable {l k}

omit [Fintype V] [Fintype J] in
theorem touches {a : Dart I V U J k} (b : Bool)
    (hh : flagHub (ends l R k a b) = some (some j)) : a ∈ groupTags l k j := by
  rcases a with z|⟨j,x,y⟩|⟨j,x,t⟩|⟨j,d⟩ <;> cases b
  all_goals simp [ends,flagHub,idle,base,port,center] at hh
  · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hh⟩))
  · subst d
    exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))

omit [Fintype J] in
theorem fee_size (l : Labels U J I V) (k : ℕ) (j : J) :
    (groupTags l k j).card + (portsAt V I j).card ≤
    (tagsAt (pile l) j).card + 2 * Fintype.card I := by
  have hh : (univ.filter fun z => l.col z = j).card ≤ (tagsAt (pile l) j).card := by
    refine card_le_card_of_injOn Sum.inr ?_ Sum.inr_injective.injOn
    intro z hz
    exact mem_tagsAt.mpr ⟨_,_,(in_pile _).mpr ⟨z,(mem_filter.mp hz).2,rfl,rfl,rfl⟩⟩
  unfold groupTags portsAt
  have he := Nat.add_le_add (card_union_le ((univ.filter (fun z => l.col z = j)).image
      (Sum.inl : U → Dart I V U J k))
    (univ.image (fun i => extra k i j))) (card_image_le (s := (univ : Finset I))
      (f := fun i => (port i j : Point I V J)))
  refine he.trans ?_
  rw [card_univ,two_mul (Fintype.card I),← add_assoc]
  exact Nat.add_le_add (Nat.add_le_add (card_image_le.trans hh)
    (card_image_le.trans_eq (card_univ))) le_rfl

end LinearArboricity.Channel.Turn
