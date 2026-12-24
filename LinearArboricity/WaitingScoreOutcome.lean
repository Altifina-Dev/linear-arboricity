import LinearArboricity.WaitingScoreMixed

/-! Recover the prescribed tolerances in the original exponents
for the exit scores and for large-side discrepancies. -/

open Real Finset
open scoped Classical

namespace LinearArboricity.Terminal.Scores
open Fragments TagTest Project Links Scale

universe u

variable {E : Type*} {V J B A : Type u} [Fintype V]
    {T : J → B → V → Finset E} {Z : Finset (B × V)}
    {S : Finset (B × V) → A → Finset E} {g : A → E → ℝ}
    {d : ℕ} {bigJ : J → Prop} {w : J → ℝ} {f z : E → Bool}

lemma unit_ninety (d : ℕ) : unit d ^ 90 = (d:ℝ)^(0.9:ℝ) := by
  rw [unit,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

lemma unit_inverse (d : ℕ) (w : ℝ) : w/unit d ^ 125 = w*(d:ℝ)^(-(5:ℝ)/4) := by
  rw [unit,← Real.rpow_mul_natCast (Nat.cast_nonneg _),div_eq_mul_inv,
    ← Real.rpow_neg (Nat.cast_nonneg _)]
  norm_num

def Passed (T : J → B → V → Finset E) (bigJ : J → Prop) (w : J → ℝ) (f : E → Bool)
    (S : Finset (B × V) → A → Finset E) (g : A → E → ℝ) (d : ℕ) (Z : Finset (B × V))
    (z : E → Bool) :=
  OK (sets T bigJ S Z) (weights g bigJ f) (tolerance d bigJ w) z

lemma Passed.scores (h : Passed T bigJ w f S g d Z z) : OK (S Z) g (fun _ => (d:ℝ)^(0.9:ℝ)) z := by
  intro i
  rw [← unit_ninety]
  exact h (.inl i)

lemma Passed.side (h : Passed T bigJ w f S g d Z z) {j : J} (hj : bigJ j) (i : B) :
    |error (bundle T j i) (Project.signed f) z| ≤ w j * (d:ℝ)^(-(5:ℝ)/4) := by
  rw [← unit_inverse]
  exact le_of_not_gt (h (.inr (⟨j,hj⟩,i)))

end LinearArboricity.Terminal.Scores
