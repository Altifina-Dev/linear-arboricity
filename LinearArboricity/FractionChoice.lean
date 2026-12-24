import LinearArboricity.Binary

/-! Any full circuit may be flipped. This is the uncut version of
the rounding step in §9, before marked visits at the hubs. -/

open Finset
open scoped Classical

namespace LinearArboricity.Signs

universe u v
variable {V : Type u} {E : Type v} {g : Ends E V} {c : Ends E Bool}
  {S : Finset E} {cs : List (List (Signed E))}

theorem Pieces.independent (h : Pieces g c S cs) (u : List (Signed E) → Bool) :
    ∃ f : E → Bool, (∀ a ∈ applyFlips u cs, f a.1.1 = a.2) ∧
      ∀ y, ∑ e ∈ S, contribution g c y e (f e) = 0 := by
  have hh (r) (hr : r ∈ cs) (y) : total g c y r = 0 := by
    obtain ⟨z,hz⟩ := (h.closed r hr).2.2
    rw [hz.total_eq,sub_self]
  obtain ⟨he,hz⟩ := flip_pieces u hh
  obtain ⟨f,hf,hs⟩ := decode_sum (p := applyFlips u cs) (by rw [he]; exact h.nodup)
    (by rw [he,h.covers]) g c
  exact ⟨f,hf,fun y => (hs y).trans (hz y)⟩

end LinearArboricity.Signs

namespace LinearArboricity.Balance

open Signs

universe u v w
variable {E : Type u} {V : Type v} {W : Type w} [Fintype E]
    {s t : E → V} {u : V → W} {f : E → ℝ} {g : E → ℤ}

theorem Split.choose (a : Split s t u f 2 g)
    (hi : ∀ x, ∃ z : ℤ, net (u ∘ s) (u ∘ t) f x = z) :
    ∃ cs, Pieces (ends (u ∘ s) (u ∘ t)) (directed E) (fractional g) cs ∧
      ∀ flags : List (Signed E) → Bool, ∃ b : E → Bool,
        (∀ e ∈ applyFlips flags cs, b e.1.1 = e.2) ∧
        (∀ e, bit g b e = 0 ∨ bit g b e = 1) ∧
        (∀ e, f e = 1 / 2 → (bit g b e = 1 ↔ b e = true)) ∧
        ∀ x, net (u ∘ s) (u ∘ t) (fun e => (bit g b e : ℝ)) x =
          net (u ∘ s) (u ∘ t) f x := by
  obtain ⟨cs,hcs⟩ := directed_pieces (a.parity hi)
  refine ⟨cs,hcs,fun flags => ?_⟩
  obtain ⟨b,hb,hs⟩ := hcs.independent flags
  refine ⟨b,hb,bit_cases g b,fun e he => ?_,fun x => ?_⟩
  · have hh := a.fixed e 1 (by rw [he]; norm_num)
    simp [bit,hh]
  · have hn := bit_net (u ∘ s) (u ∘ t) g b x a.range
    rw [hs, a.balance,Int.cast_ofNat,Int.cast_zero,add_zero] at hn
    exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hn

end LinearArboricity.Balance
