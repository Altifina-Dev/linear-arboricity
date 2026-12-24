import LinearArboricity.PaymentEndLabels
import LinearArboricity.PrimeFlatHalve

/-! Before activation each vertex has just one nonempty slot.
Its capacity is the ordinary degree plus the number of tags. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {k d c r n : ℕ}
    {D : J → Task V k} {q t : ℝ} {M : J → V → ℕ}

open Terminal.Project

namespace Flat

noncomputable def prepare_level (l : Labels U J I V) :=
  prepare l.tags (fun _ => False) (fun u => (l.location u,false)) l.flag

lemma within (h : Turn.Capacity l H c) :
    Within (prepare_level l) (sheets H) ∅ (fun _ _ => false) c := by
  rintro ⟨x,b⟩
  have he : usedAt (sheets H) ∅ (fun _ _ => false) (x,b) =
      if b then ∅ else (sheets H).neighborFinset x := by
    ext y
    cases b <;> simp [usedAt_iff]
  have ht : (prepare_level l).used ∅ (x,b) =
      if b then ∅ else Terminal.Project.pile l.location x := by
    ext y
    cases b <;> simp [used_iff,pile_mem,prepare_level,prepare]
  rw [he,ht]
  cases b
  · simpa [quota] using l.space h x
  · simp [quota]

variable {F : I → Bool → SimpleGraph V} {w : U → Bool}

lemma room (h : Capacity (prepare_level l) F ∅ (fun _ _ => false) (2*c) w) :
    Turn.Capacity (l.branch w) (nextGraph F) c := by
  rintro ⟨i,b⟩ v
  have hh := h b ((i,v),false)
  have ht : Turn.rows (l.branch w) (i,b) v =
      (((prepare_level l).used ∅ ((i,v),false)).filter fun e => w e = b) := by
    ext y
    simp [Turn.rows,used_iff,prepare_level,prepare,Labels.location,Labels.branch]
    tauto
  rw [ht]
  simp only [quota,notMem_empty,↓reduceIte,Bool.false_eq_true,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hh
  refine le_trans (Nat.add_le_add_right ?_ _) hh
  change (F i b).degree v ≤ _
  rw [← card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn (Prod.mk i) ?_ (fun _ _ _ _ he => (Prod.mk.inj he).2)
  intro x hx
  exact usedAt_iff.mpr ⟨⟨rfl,(mem_neighborFinset _ _ _).mp hx⟩,by simp⟩

end Flat
end LinearArboricity.Channel
