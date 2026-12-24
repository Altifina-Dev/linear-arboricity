import LinearArboricity.Fraction
import LinearArboricity.Signs

/-! Edges with odd rounded numerators have even degree at each vertex.
Both ends of every loop enter this calculation. -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

open Signs

universe u v
variable {E : Type u} {V : Type v} [Fintype E]

noncomputable def fractional (g : E → ℤ) := univ.filter fun e => g e = 1

noncomputable def flux (s t : E → V) (g : E → ℤ) (x : V) (e : E) : ℤ :=
  (if s e = x then g e else 0) - (if t e = x then g e else 0)

def ends (s t : E → V) : Ends E V := fun e b => if b then t e else s e

omit [Fintype E] in
theorem even_term (s t : E → V) (g : E → ℤ) (x : V) (e : E)
    (h : 0 ≤ g e ∧ g e ≤ 2) :
    2 ∣ (if g e = 1 then (inc (ends s t) e x : ℤ) else 0) - flux s t g x e := by
  simp only [inc,ends, Bool.false_eq_true, if_false, if_true,flux]
  split_ifs <;> omega

theorem even_fractional (s t : E → V) (g : E → ℤ)
    (h : ∀ e, 0 ≤ g e ∧ g e ≤ 2)
    (hn : ∀ x, ∃ z : ℤ, net s t (fun e => (g e : ℝ)) x = 2 * z) :
    EvenAt (ends s t) (fractional g) := by
  intro x
  have he : 2 ∣ (degree (ends s t) (fractional g) x : ℤ) - ∑ e, flux s t g x e := by
    rw [degree,fractional,Nat.cast_sum,sum_filter,← sum_sub_distrib]
    exact dvd_sum fun e _ => even_term s t g x e (h e)
  obtain ⟨z,hz⟩ := hn x
  have hh : ∑ e, flux s t g x e = 2 * z := by
    apply Int.cast_injective (α := ℝ)
    simpa [flux,net,apply_ite Int.cast] using hz
  obtain ⟨m,hm⟩ := he
  exact ⟨(m + z).toNat, by omega⟩

theorem Split.parity {W : Type*} {s t : E → V} {u : V → W} {f : E → ℝ} {g : E → ℤ}
    (a : Split s t u f 2 g)
    (hi : ∀ x, ∃ z : ℤ, net (u ∘ s) (u ∘ t) f x = z) :
    EvenAt (ends (u ∘ s) (u ∘ t)) (fractional g) := by
  refine even_fractional _ _ _ a.range (fun x => ?_)
  obtain ⟨z,hz⟩ := hi x
  exact ⟨z, by rw [a.balance, hz, Int.cast_ofNat]⟩

end LinearArboricity.Balance
