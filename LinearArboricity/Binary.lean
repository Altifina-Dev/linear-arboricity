import LinearArboricity.FractionParity
import LinearArboricity.Directed

/-! Completing a half-integral split, §9. A fractional arc goes to the
first child exactly when its sign is positive. Only fractional ends can
change a vertex balance. -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

open Signs

universe u v
variable {E : Type u} {V : Type v}

noncomputable def bit (g : E → ℤ) (f : E → Bool) (e : E) : ℤ :=
  if g e = 1 then (if f e then 1 else 0) else if g e = 2 then 1 else 0

theorem bit_cases (g : E → ℤ) (f : E → Bool) (e : E) :
    bit g f e = 0 ∨ bit g f e = 1 := by unfold bit; split_ifs <;> simp

theorem bit_flux (s t : E → V) (g : E → ℤ) (f : E → Bool) (e : E) (x : V)
    (h : 0 ≤ g e ∧ g e ≤ 2) :
    2 * flux s t (bit g f) x e =
      flux s t g x e + if g e = 1 then
        contribution (ends s t) (directed E) x e (f e) else 0 := by
  have hh : g e = 0 ∨ g e = 1 ∨ g e = 2 := by omega
  rcases hh with hh | hh | hh <;> cases hf : f e <;>
    simp [flux,bit,hh,hf,contribution,directed,ends,value] <;> split_ifs <;> omega

variable [Fintype E]

theorem flux_net (s t : E → V) (g : E → ℤ) (x : V) :
    ((∑ e, flux s t g x e : ℤ) : ℝ) = net s t (fun e => (g e : ℝ)) x := by
  simp [net,flux,apply_ite Int.cast]

theorem bit_net (s t : E → V) (g : E → ℤ) (f : E → Bool) (x : V)
    (h : ∀ e, 0 ≤ g e ∧ g e ≤ 2) :
    2 * net s t (fun e => (bit g f e : ℝ)) x = net s t (fun e => (g e : ℝ)) x +
      ((∑ e ∈ fractional g, contribution (ends s t) (directed E) x e (f e) : ℤ) : ℝ) := by
  rw [← flux_net, ← flux_net]
  have hh : 2 * (∑ e, flux s t (bit g f) x e) =
      (∑ e, flux s t g x e) + ∑ e ∈ fractional g, contribution (ends s t) (directed E) x e (f e) := by
    rw [mul_sum,fractional,sum_filter,← sum_add_distrib]
    exact sum_congr rfl fun e _ => bit_flux s t g f e x (h e)
  exact_mod_cast hh

end LinearArboricity.Balance
