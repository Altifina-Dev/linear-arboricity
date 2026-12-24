import LinearArboricity.SumLoss
import LinearArboricity.FractionChoice
import Mathlib.Tactic.Linarith

/-! Rounding after cuts, §9.2. Dividing by two converts the error of
two units in a signed sum into one unit at a hub. -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

open Signs

universe u v w
variable {E : Type u} {V : Type v} {W : Type w} [Fintype E]
    {s t : E → V} {u : V → W} {f : E → ℝ} {g : E → ℤ}

theorem Split.after_cuts (a : Split s t u f 2 g)
    (hi : ∀ x, ∃ z : ℤ, net (u ∘ s) (u ∘ t) f x = z) :
    ∃ cs, Pieces (ends (u ∘ s) (u ∘ t)) (directed E) (fractional g) cs ∧
      ∀ (cuts : Signed E → Option Bool) (start : List (Signed E) → Bool),
      ∃ b : E → Bool, (∀ a ∈ cutAll cuts start cs, b a.1.1 = a.2) ∧
        (∀ e, bit g b e = 0 ∨ bit g b e = 1) ∧
        (∀ e, f e = 1 / 2 → (bit g b e = 1 ↔ b e = true)) ∧
        ∀ x, |net (u ∘ s) (u ∘ t) (fun e => (bit g b e : ℝ)) x -
          net (u ∘ s) (u ∘ t) f x| ≤
          charges (ends (u ∘ s) (u ∘ t)) x cuts cs.flatten := by
  obtain ⟨cs,hcs⟩ := directed_pieces (a.parity hi)
  refine ⟨cs,hcs,fun cuts start => ?_⟩
  obtain ⟨b,hb,hs⟩ := hcs.cut cuts start
  refine ⟨b,hb,bit_cases g b,fun e he => ?_,fun x => ?_⟩
  · have hh := a.fixed e 1 (by rw [he]; norm_num)
    simp [bit,hh]
  · have hn := bit_net (u ∘ s) (u ∘ t) g b x a.range
    rw [a.balance,Int.cast_ofNat] at hn
    obtain ⟨hl,hr⟩ := abs_le.mp (hs x)
    have hl' := (Int.cast_le (R := ℝ)).mpr hl
    have hr' := (Int.cast_le (R := ℝ)).mpr hr
    simp only [Int.cast_neg,Int.cast_mul,Int.cast_ofNat] at hl' hr'
    exact abs_le.mpr ⟨by linarith only [hn, hl'], by linarith only [hn, hr']⟩

end LinearArboricity.Balance
