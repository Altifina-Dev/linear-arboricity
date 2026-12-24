import LinearArboricity.RoundingStage

/-! Rounding a count between zero and one keeps integral values fixed.
Both children inherit the same absolute error. -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

universe u v w
variable {E : Type u} {V : Type v} {W : Type w} [Fintype E] [Fintype V] [Fintype W]
    {s t : E → V} {u : V → W} {f : E → ℝ}

def Divide (X : Finset E) (Y : Bool → Finset E) : Prop :=
  ∀ e i, e ∈ Y i ↔ e ∈ X ∧ e ∉ Y (!i)

noncomputable def piece (X : Finset E) (b : E → Bool) (i : Bool) :=
  X.filter (fun e => b e = i)

omit [Fintype E] in
theorem piece_divide (X : Finset E) (b : E → Bool) : Divide X (piece X b) := by
  intro e i
  cases i <;> cases h : b e <;> simp [piece,h]

omit [Fintype E] in
theorem piece_count (X : Finset E) (b : E → Bool) :
    (piece X b false).card + (piece X b true).card = X.card := by
  rw [piece,piece,card_filter,card_filter,← sum_add_distrib]
  conv_rhs => rw [show X.card = ∑ _e ∈ X, (1:ℕ) by simp]
  exact sum_congr rfl fun e _ => by cases b e <;> simp

theorem unit_round {a : ℝ} {z : ℤ} (ha : 0 ≤ a ∧ a ≤ 1) (hz : z = ⌊a⌋ ∨ z = ⌈a⌉) :
    (z = 0 ∨ z = 1) ∧ (a = 0 → z = 0) ∧ (a = 1 → z = 1) := by
  have hh : -1 < (z : ℝ) ∧ (z : ℝ) < 2 := by
    rcases hz with rfl|rfl
    · constructor <;> linarith only [ha.1,ha.2,Int.floor_le a,Int.lt_floor_add_one a]
    · constructor <;> linarith only [ha.1,ha.2,Int.le_ceil a,Int.ceil_lt_add_one a]
  have hi : -1 < z ∧ z < 2 := by exact_mod_cast hh
  refine ⟨by omega,?_,?_⟩ <;> intro he <;> simp [he] at hz <;> exact hz

noncomputable def masked (X : Finset E) (f : E → ℝ) (e : E) := if e ∈ X then f e else 0

omit [Fintype V] in
theorem tally_mask (X : Finset E) (s : E → V) (f : E → ℝ) (x : V) :
    tally s (masked X f) x = ∑ e ∈ X.filter (fun e => s e = x), f e := by
  rw [tally,sum_filter]
  have hh : univ.filter (fun e => e ∈ X) = X := by ext; simp
  conv_rhs => rw [← hh,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases he : e ∈ X <;> simp [he,masked]

end LinearArboricity.Balance
