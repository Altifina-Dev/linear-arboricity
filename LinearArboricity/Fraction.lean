import LinearArboricity.Collect
import Mathlib.Tactic.Ring

/-! Rounding a split in §9.2. The same collected arcs give integral
choices for coarse groups and half-integral choices within a stage. -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

universe u v w

variable {E : Type u} {V : Type v} {W : Type w} [Fintype E] [Fintype V] [Fintype W]

def Near (r : ℝ) (a : ℤ) := a = ⌊r⌋ ∨ a = ⌈r⌉

theorem Near.error {r : ℝ} {a : ℤ} (h : Near r a) : |(a : ℝ) - r| < 1 := by
  rw [abs_lt]
  rcases h with rfl | rfl
  · constructor <;> linarith [Int.floor_le r, Int.lt_floor_add_one r]
  · constructor <;> linarith [Int.le_ceil r, Int.ceil_lt_add_one r]

theorem Near.stays {r : ℝ} {a z : ℤ} (h : Near r a) (he : r = z) : a = z := by
  subst r
  simpa [Near] using h

theorem Near.bound {r : ℝ} {a k : ℤ} (h : Near r a) (hl : 0 ≤ r) (hu : r ≤ k) :
    0 ≤ a ∧ a ≤ k := by
  obtain ⟨hb,hc⟩ := abs_lt.mp h.error
  have hh : (-1 : ℤ) < a := by exact_mod_cast (show (-1 : ℝ) < a by linarith)
  have he : a < k + 1 := by exact_mod_cast (show (a : ℝ) < k + 1 by linarith)
  omega

omit [Fintype V] in
theorem net_smul (s t : E → V) (f : E → ℝ) (a : ℝ) (x : V) :
    net s t (fun e => a * f e) x = a * net s t f x := by
  rw [net,net,mul_sum]
  exact sum_congr rfl fun e _ => by rw [mul_sub]; split_ifs <;> simp

/-- Bins may have signed totals. A bin consisting entirely of leaving
arcs simply counts the arcs given to the first child. -/
structure Split (s t : E → V) (u : V → W) (f : E → ℝ) (k : ℤ)
    (g : E → ℤ) : Prop where
  range : ∀ e, 0 ≤ g e ∧ g e ≤ k
  fixed : ∀ e (z : ℤ), k * f e = z → g e = z
  bins : ∀ v, |net s t (fun e => (g e : ℝ)) v - k * net s t f v| < 1
  balance : ∀ x, net (u ∘ s) (u ∘ t) (fun e => (g e : ℝ)) x =
    k * net (u ∘ s) (u ∘ t) f x

theorem split_exists (s t : E → V) (u : V → W) (f : E → ℝ)
    (h : ∀ e, 0 ≤ f e ∧ f e ≤ 1) (hi : ∀ x, ∃ z : ℤ, net (u ∘ s) (u ∘ t) f x = z)
    (k : ℤ) (hk : 0 ≤ k) : ∃ g, Split s t u f k g := by
  have hh (x : W) : ∃ z : ℤ, net (u ∘ s) (u ∘ t) (fun e => k * f e) x = z := by
    obtain ⟨z, hz⟩ := hi x
    exact ⟨k * z,by rw [net_smul,hz,Int.cast_mul]⟩
  obtain ⟨g,b,hg,hb,hv,hu⟩ := collected s t u _ hh
  have hp : (0 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨g,fun e => Near.bound (hg e) (mul_nonneg hp (h e).1)
    (mul_le_of_le_one_right hp (h e).2), fun e _ he => Near.stays (hg e) he,
    fun v => ?_, fun x => ?_⟩
  · rw [hv,← net_smul]
    exact Near.error (hb v)
  · rw [hu,net_smul]

end LinearArboricity.Balance
