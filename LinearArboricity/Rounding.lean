import LinearArboricity.BalancedChoice

/-! Rounding a flow as in §3, including loops and parallel arcs.
Put the fractional part of an arc at its tail and the complement at
its head. Each arc now has mass one and all vertex masses are integers. -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

universe u v

variable {E : Type u} {V : Type v} [Fintype E] [Fintype V]
variable (s t : E → V)

noncomputable def net (f : E → ℝ) (x : V) :=
  ∑ e, ((if s e = x then f e else 0) - (if t e = x then f e else 0))

noncomputable def mass (f : E → ℝ) (e : E) (x : V) :=
  (if s e = x then f e else 0) + (if t e = x then 1 - f e else 0)

omit [Fintype V] in
theorem net_add (f g : E → ℝ) (x : V) :
    net s t (fun e => f e + g e) x = net s t f x + net s t g x := by
  unfold net
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> linarith

omit [Fintype V] in
theorem net_int (f : E → ℤ) (x : V) :
    ∃ a : ℤ, net s t (fun e => (f e : ℝ)) x = a := by
  refine ⟨∑ e, ((if s e = x then f e else 0) - (if t e = x then f e else 0)), ?_⟩
  simp [net, apply_ite Int.cast]

omit [Fintype V] in
theorem mass_net (f : E → ℝ) (x : V) :
    ∑ e, mass s t f e x = net s t f x + ((univ.filter fun e => t e = x).card : ℝ) := by
  have hi : ((univ.filter fun e => t e = x).card : ℝ) =
      ∑ e, if t e = x then (1 : ℝ) else 0 := by simp
  rw [hi, net, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  unfold mass
  split_ifs <;> linarith

omit [Fintype V] in
theorem integral_load (f : E → ℝ) (h : ∀ x, ∃ a : ℤ, net s t f x = a)
    (x : V) : ∃ b : ℕ, ∑ e, mass s t (fun e => Int.fract (f e)) e x = b := by
  obtain ⟨a, ha⟩ := h x
  obtain ⟨b, hb⟩ := net_int s t (fun e => ⌊f e⌋) x
  have he := net_add s t (fun e => (⌊f e⌋ : ℝ)) (fun e => Int.fract (f e)) x
  simp only [Int.floor_add_fract, hb, ha] at he
  let z := a - b + (univ.filter fun e => t e = x).card
  have hc : ∑ e, mass s t (fun e => Int.fract (f e)) e x = (z : ℝ) := by
    rw [mass_net]
    simp only [z, Int.cast_add, Int.cast_sub, Int.cast_natCast]
    linarith only [he]
  have hz : (0 : ℝ) ≤ z := by
    rw [← hc]
    refine sum_nonneg fun e _ => add_nonneg ?_ ?_
    · split <;> first | exact Int.fract_nonneg _ | exact le_rfl
    · split <;> first | exact sub_nonneg.mpr (Int.fract_lt_one _).le | exact le_rfl
  refine ⟨z.toNat, hc.trans ?_⟩
  exact_mod_cast (Int.toNat_of_nonneg (by exact_mod_cast hz : 0 ≤ z)).symm

theorem choose_ends (f : E → ℝ) (h : ∀ x, ∃ a : ℤ, net s t f x = a) :
    ∃ c : E → V, (∀ e, 0 < mass s t (fun e => Int.fract (f e)) e (c e)) ∧
      ∀ x, ((univ.filter fun e => c e = x).card : ℝ) =
        ∑ e, mass s t (fun e => Int.fract (f e)) e x := by
  choose b hb using integral_load s t f h
  have hw (e x) : 0 ≤ mass s t (fun e => Int.fract (f e)) e x := by
    refine add_nonneg ?_ ?_
    · split <;> first | exact Int.fract_nonneg _ | exact le_rfl
    · split <;> first | exact sub_nonneg.mpr (Int.fract_lt_one _).le | exact le_rfl
  have hr (e) : ∑ x, mass s t (fun e => Int.fract (f e)) e x = 1 := by
    simp [mass, sum_add_distrib]
  obtain ⟨c,hc,he⟩ := exact_assignment hw hr hb
  exact ⟨c,hc,fun x => by rw [he, hb]⟩

end LinearArboricity.Balance
