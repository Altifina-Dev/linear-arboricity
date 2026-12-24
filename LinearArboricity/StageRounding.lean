import LinearArboricity.Scattered
import LinearArboricity.Mixed

/-! Rounding at a whole level. Random bits are exposed only after all
the walks and cuts have been chosen. The signs decide every tag with
the same variables used for the tag tests. -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

open Signs Fragments

universe u v w z

variable {E : Type u} {V : Type v} {W : Type w} {J : Type z}
    [Fintype E] [Fintype V] [Fintype W] [Fintype J]
    {s t : E → V} {u : V → W} {f : E → ℝ} {hub : V → Option J} {m : ℕ}

def endpoints (s t : E → V) (u : V → W) :=
  ends (Sum.map s u) (sink t W)

def stageHub (W : Type w) (hub : V → Option J) : V ⊕ W → Option J :=
  Sum.elim hub (fun _ => none)

noncomputable def paid (s t : E → V) (u : V → W)
    (L : List (List (Signed (E ⊕ V)))) (C : Finset (Signed (E ⊕ V)))
    (x : Signed (E ⊕ V) → Bool) (v : V) : ℝ :=
  charges (endpoints s t u) (.inl v) (cuts C x) L.flatten

theorem round_level (hf : ∀ e, 0 ≤ f e ∧ f e ≤ 1)
    (hi : ∀ x, ∃ z : ℤ, net (u ∘ s) (u ∘ t) f x = z)
    (hub : V → Option J) (hm : 0 < m) :
    ∃ (S : Finset (E ⊕ V)), ∃ L C name flip,
      (∀ e, f e = 1/2 → Sum.inl e ∈ S) ∧
      Signals (endpoints s t u) (directed (E ⊕ V)) S (stageHub W hub) m L C name flip ∧
      ∀ x : Signed (E ⊕ V) → Bool, ∃ z, Mixed s t u f hub (paid s t u L C x) z ∧
        ∀ e, f e = 1/2 → (z e = 1 ↔ x (name (.inl e)) = flip (.inl e)) := by
  obtain ⟨g,hg⟩ := split_exists (Sum.map s u) (sink t W) id (augmented s t f)
    (augmented_range hf s t) (augmented_integer hi) 2 (by decide)
  obtain ⟨L,hL,ha⟩ := hg.after_cuts (augmented_integer hi)
  have hc : Pieces (endpoints s t u) (directed (E ⊕ V)) (fractional g) L := hL
  obtain ⟨C,name,flip,hC⟩ := signal_choice hc (stageHub W hub) hm
  have hh (e) (he : f e = 1/2) : Sum.inl e ∈ fractional g :=
    mem_filter.mpr ⟨mem_univ _,hg.fixed (.inl e) 1 (by simp [augmented,he])⟩
  refine ⟨_,_,_,_,_,hh,hC,?_⟩
  intro x
  obtain ⟨b,hb,_,hhalf,h⟩ := ha (cuts C x) (initial x)
  refine ⟨_,mixed_bits hg b ?_ ?_,?_⟩
  · intro y
    cases y with
    | inl v => exact h (.inl v)
    | inr w =>
      have hw := h (.inr w)
      have hz := inactive hC.cuts (.inr w) rfl x
      exact hw.trans_eq (show (charges (endpoints s t u) (.inr w)
        (cuts C x) L.flatten : ℝ) = 0 by rw [hz,Int.cast_zero])
  · intro v hv
    unfold paid
    rw [inactive hC.cuts (.inl v) hv x,Int.cast_zero]
  · intro e he
    rw [hhalf (.inl e) he,hC.names.read x hb _ (hh e he)]
    exact beq_iff_eq

end LinearArboricity.Balance
