import LinearArboricity.Rounding

/-! Integral rounding of all arcs with unchanged net flow at each vertex. -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

universe u v

variable {E : Type u} {V : Type v} [Fintype E] [Fintype V]
variable (s t : E → V)

theorem round_arcs (f : E → ℝ) (h : ∀ x, ∃ a : ℤ, net s t f x = a) :
    ∃ g : E → ℤ, (∀ e, g e = ⌊f e⌋ ∨ g e = ⌈f e⌉) ∧
      ∀ x, net s t (fun e => (g e : ℝ)) x = net s t f x := by
  obtain ⟨c,hc,hx⟩ := choose_ends s t f h
  let a (e : E) : ℤ := if c e = t e then 0 else 1
  have ha (e) (hn : c e ≠ t e) : s e = c e ∧ 0 < Int.fract (f e) := by
    have hh := hc e
    unfold mass at hh
    rw [if_neg (Ne.symm hn), add_zero] at hh
    split at hh
    · exact ⟨by assumption,hh⟩
    · exact False.elim (lt_irrefl _ hh)
  refine ⟨fun e => ⌊f e⌋ + a e, fun e => ?_, fun x => ?_⟩
  · by_cases he : c e = t e
    · exact Or.inl (by simp [a, he])
    · right
      have hh := (ha e he).2
      have hi := Int.ceil_eq_add_one_sub_fract (ne_of_gt hh)
      have hn := Int.floor_add_fract (f e)
      change ⌊f e⌋ + a e = ⌈f e⌉
      rw [show a e = 1 from if_neg he]
      apply Int.cast_injective (α := ℝ)
      rw [Int.cast_add, Int.cast_one]
      linarith only [hi,hn]
  · have hm (e) : mass s t (fun i => (a i : ℝ)) e x =
        if c e = x then 1 else 0 := by
      by_cases he : c e = t e
      · simp [mass, a, he]
      · simp [mass, a, he, (ha e he).1]
    have hh : ∑ e, mass s t (fun i => (a i : ℝ)) e x =
        ∑ e, mass s t (fun i => Int.fract (f i)) e x := by
      simp only [hm, sum_boole]
      exact hx x
    rw [mass_net, mass_net, add_left_inj] at hh
    simp only [Int.cast_add]
    rw [net_add, hh, ← net_add]
    simp only [Int.floor_add_fract]

end LinearArboricity.Balance
