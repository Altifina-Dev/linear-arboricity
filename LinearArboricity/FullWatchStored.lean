import LinearArboricity.FullWatchWindows
import LinearArboricity.PaymentEndSupply

/-! A simultaneous family at the entry to a main stage. The previous
batches can be the finished colors, which contain every original path
of real edges. The sets in the archive may include pool endpoint sets. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment

universe u

variable {V : Type u} [Fintype V] {A W : Finset (Finset V)} {b : Setup V}
    {i : b.Time} {s : Position b i.val} {c : ColorsAt b i s A}

namespace Setup
variable (b : Setup V)

theorem guard_extra (w : b.Walls) (h : Watch b.d 5 A)
    {r : ℕ} (hw : Watch b.d r W) (hr : r ≤ 5) :
    Protect.Measures (Sum.elim (b.allTests w A) (Protect.exterior W))
      (Sum.elim (b.allBounds w A) (Protect.exteriorSize W)) 6 b.d := by
  have hd := b.sampling.degree
  have hh := (b.guard_all w h).combine hw.measures (by omega)
  refine ⟨hh.range,hh.bound,hh.large,?_⟩
  intro v
  have h₁ := (b.guard_fixed w).overlap v
  have h₂ := (Watch.measures (b := b) h).overlap v
  have h₃ := (Watch.measures (b := b) hw).overlap v
  rw [card_filter] at h₁ h₂ h₃
  unfold allTests
  rw [card_filter,Fintype.sum_sum_type,Fintype.sum_sum_type]
  have hs : b.d^r ≤ b.d^5 := Nat.pow_le_pow_right (by omega) hr
  refine (Nat.add_le_add (Nat.add_le_add h₁ h₂) (h₃.trans hs)).trans ?_
  rw [pow_succ b.d 5]
  exact le_trans (by omega : b.d^5 + b.d^5 + b.d^5 ≤ b.d^5 * 3)
    (Nat.mul_le_mul_left _ (by omega))

noncomputable def stored (i : b.Time) (F : Colors V b.ks) :=
  (prior b.ks i.val).biUnion fun j => WindowSets.family (F j) (window b.d)

noncomputable def storedTests (w : b.Walls) (A : Finset (Finset V))
    (i : b.Time) (F : Colors V b.ks) :=
  Sum.elim (b.allTests w A) (Protect.exterior (b.stored i F))

noncomputable def storedBounds (w : b.Walls) (A : Finset (Finset V))
    (i : b.Time) (F : Colors V b.ks) :=
  Sum.elim (b.allBounds w A) (Protect.exteriorSize (b.stored i F))

theorem guard_stored_six (w : b.Walls) (h : Watch b.d 5 A) (i : b.Time) (F : Colors V b.ks)
    (hd : ∀ j ∈ prior b.ks i.val, ∀ k v, (F j k).degree v ≤ 2) :
    Protect.Measures (b.storedTests w A i F) (b.storedBounds w A i F) 6 b.d :=
  b.guard_extra w h (WindowSets.batches (b := b) (F := F) _ hd) (by decide)

theorem guard_stored (w : b.Walls) (h : Watch b.d 5 A) (i : b.Time) (F : Colors V b.ks)
    (hd : ∀ j ∈ prior b.ks i.val, ∀ k v, (F j k).degree v ≤ 2) :
    Protect.Measures (b.storedTests w A i F) (b.storedBounds w A i F)
      (Endgame.power - 1) b.d := by
  have hh := b.guard_stored_six w h i F hd
  refine ⟨hh.range,hh.bound,hh.large,fun v => (hh.overlap v).trans ?_⟩
  exact Nat.pow_le_pow_right (by have := b.sampling.degree; omega) (by decide)

end Setup

end LinearArboricity.Payment
