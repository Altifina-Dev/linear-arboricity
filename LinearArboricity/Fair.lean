import LinearArboricity.TwoPieces
import LinearArboricity.Experiments

/-! A bound on the sum of rounded values together with the same bound
on the complementary sum gives exact integer capacities. -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

universe u v w
variable {E : Type u} {V : Type v} {W : Type w} [Fintype E] [Fintype V] [Fintype W]
    {s t : E → V} {u : V → W} {f : E → ℝ}

open Potential
variable {X Y : Finset E} {b : E → Bool} {i : Bool} {α a : ℝ} {k : ℕ}

noncomputable def target (X : Finset E) (f : E → ℝ) (i : Bool) :=
  if i then ∑ e ∈ X, f e else (X.card : ℝ) - ∑ e ∈ X, f e

def Fair (X : Finset E) (f : E → ℝ) (b : E → Bool) : Prop :=
  ∀ i, |((piece X b i).card : ℝ) - target X f i| < 1

omit [Fintype E] in
theorem fair (h : |((piece X b true).card : ℝ) - ∑ e ∈ X, f e| < 1) :
    Fair X f b := by
  intro i
  cases i
  · have hh : ((piece X b false).card : ℝ) + (piece X b true).card = X.card := by
      exact_mod_cast piece_count X b
    change |((piece X b false).card : ℝ) - (X.card - ∑ e ∈ X, f e)| < 1
    rw [abs_lt] at h ⊢
    constructor <;> linarith only [h.1,h.2,hh]
  · exact h

omit [Fintype E] in
theorem Fair.capacity (h : Fair X f b) (ht : target X f i ≤ k) :
    (piece X b i).card ≤ k := by
  have he : ((piece X b i).card : ℝ) < k + 1 := by linarith only [(abs_lt.mp (h i)).2,ht]
  exact Nat.le_of_lt_succ (by exact_mod_cast he)

omit [Fintype E] in
theorem target_eq {n t : ℝ} (h : (∑ e ∈ X, f e) + (n-X.card)*t = α*n) (i : Bool) :
    target X f i = share α i * n - share t i * (n-X.card) := by
  cases i
  · change (X.card : ℝ) - ∑ e ∈ X, f e = (1-α)*n - (1-t)*(n-X.card)
    linarith only [h]
  · change ∑ e ∈ X, f e = α*n - t*(n-X.card)
    linarith only [h]

omit [Fintype E] in
theorem Fair.accuracy {n t : ℝ} (h : Fair X f b) (ht : 0 ≤ t ∧ t ≤ 1)
    (hn : (X.card : ℝ) ≤ n) (he : (∑ e ∈ X, f e) + (n-X.card)*t = α*n) (i : Bool) :
    |((piece X b i).card : ℝ) - share α i * n| < 1 + (n-X.card) := by
  have hh : 0 ≤ share t i ∧ share t i ≤ 1 := by
    cases i
    · change 0 ≤ 1-t ∧ 1-t ≤ 1
      constructor <;> linarith only [ht.1,ht.2]
    · exact ht
  have hc := h i
  rw [target_eq he,abs_lt] at hc
  rw [abs_lt]
  constructor <;> linarith only [hc.1,hc.2,hn,mul_nonneg hh.1 (sub_nonneg.mpr hn),
    mul_le_mul_of_nonneg_right hh.2 (sub_nonneg.mpr hn)]

end LinearArboricity.Balance
