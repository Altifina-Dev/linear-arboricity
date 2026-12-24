import LinearArboricity.BalancedChoice
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

/-! Distributing cuts at hub visits, §9.1.2. Walk i has n i visits,
numbered from zero. The same hub may occur on several walks. -/

open Finset
open scoped Classical

namespace LinearArboricity.Marks

universe u v
variable {I : Type u} [Fintype I] {J : Type v} [Fintype J] {s : ℕ}

noncomputable def visits (n : I → ℕ) :=
  univ.biUnion fun i => (range (n i)).image fun a => (i,a)

@[simp] theorem mem_visits {n : I → ℕ} {a : I × ℕ} :
    a ∈ visits n ↔ a.2 < n a.1 := by
  rcases a with ⟨i,k⟩
  simp [visits]

noncomputable def blocks (n : I → ℕ) (s : ℕ) := visits fun i => n i / s

variable {n : I → ℕ}

def atVisit (b : ↥(blocks n s)) (k : Fin s) : I × ℕ := (b.val.1,b.val.2 * s + k.val)

theorem atVisit_mem (b : ↥(blocks n s)) (k : Fin s) : atVisit b k ∈ visits n := by
  have hh : b.val.2 < n b.val.1 / s := mem_visits.mp b.property
  have he := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hh)
  have hc := Nat.div_mul_le_self (n b.val.1) s
  rw [Nat.succ_mul] at he
  rw [mem_visits]
  unfold atVisit
  dsimp only
  omega

theorem number_unique {a b k l : ℕ} (hk : k < s) (hl : l < s)
    (he : a * s + k = b * s + l) : a = b ∧ k = l := by
  have hh : a = b := by
    rcases lt_trichotomy a b with h | h | h
    · have h' := Nat.mul_le_mul_right s (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at h'
      omega
    · exact h
    · have h' := Nat.mul_le_mul_right s (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at h'
      omega
  subst b
  exact ⟨rfl,by omega⟩

theorem atVisit_inj :
    Function.Injective (fun p : ↥(blocks n s) × Fin s => atVisit p.1 p.2) := by
  rintro ⟨a,k⟩ ⟨b,l⟩ h
  have he : a.val.1 = b.val.1 ∧ a.val.2 * s + k.val = b.val.2 * s + l.val := Prod.mk.inj h
  obtain ⟨hh,hk⟩ := number_unique k.isLt l.isLt he.2
  exact Prod.ext (Subtype.ext (Prod.ext he.1 hh)) (Fin.ext hk)

noncomputable def hit (hub : I × ℕ → J) (j : J) (n : I → ℕ) (s : ℕ) :=
  (univ : Finset (↥(blocks n s) × Fin s)).filter fun p => hub (atVisit p.1 p.2) = j

omit [Fintype J] in
theorem hit_le (hub : I × ℕ → J) (j : J) (n : I → ℕ) (s : ℕ) :
    (hit hub j n s).card ≤ ((visits n).filter fun a => hub a = j).card := by
  rw [← card_image_of_injective _ atVisit_inj]
  apply card_le_card
  intro a ha
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  exact mem_filter.mpr ⟨atVisit_mem _ _,(mem_filter.mp hp).2⟩

end LinearArboricity.Marks
