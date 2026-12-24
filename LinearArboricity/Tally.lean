import LinearArboricity.RoundArcs
import Mathlib.Data.Fintype.BigOperators

/-! Sums on fibers of a map. Category totals and vertex totals in §9
are related by composing two such maps. -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

universe u v w z

noncomputable def tally {E : Type u} [Fintype E] {V : Type v}
    (s : E → V) (f : E → ℝ) (x : V) := ∑ e, if s e = x then f e else 0

variable {E : Type u} {V : Type v} {W : Type w} {F : Type z} [Fintype E] [Fintype F]

theorem net_eq (s t : E → V) (f : E → ℝ) (x : V) :
    net s t f x = tally s f x - tally t f x := by rw [net,sum_sub_distrib]; rfl

theorem tally_comp [Fintype V] (s : E → V) (v : V → W) (f : E → ℝ) (x : W) :
    tally (v ∘ s) f x = tally v (tally s f) x := by
  unfold tally
  conv_rhs => rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp

theorem tally_inl (s : E → V) (t : F → W) (f : E ⊕ F → ℝ) (x : V) :
    tally (Sum.map s t) f (.inl x) = tally s (fun e => f (.inl e)) x := by
  simp [tally,Fintype.sum_sum_type]

theorem tally_inr (s : E → V) (t : F → W) (f : E ⊕ F → ℝ) (x : W) :
    tally (Sum.map s t) f (.inr x) = tally t (fun e => f (.inr e)) x := by
  simp [tally,Fintype.sum_sum_type]

theorem tally_const (s : E → V) (w : ℝ) (x : V) :
    tally s (fun _ => w) x = ((univ.filter fun e => s e = x).card : ℝ) * w := by
  rw [tally, ← sum_filter,sum_const,nsmul_eq_mul]

theorem tally_int (s : E → V) (f : E → ℤ) (x : V) :
    ∃ n : ℤ, tally s (fun e => (f e : ℝ)) x = n := by
  exact ⟨∑ e ∈ univ.filter (fun e => s e = x), f e, by rw [tally, ← sum_filter,Int.cast_sum]⟩

end LinearArboricity.Balance
