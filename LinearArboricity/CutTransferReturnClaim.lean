import LinearArboricity.CutTestReturnLayers
import LinearArboricity.CutTransferReturnScale

/-!
# Choosing the return layers of §11

The complement of A consists of vertices already used by the connections.
Permuting A preserves a prescribed partition into sets of the same size.
The two end sets stay fixed. All ordered pairs of the required types have
the stated degree and cut bounds and a perfect matching.
-/

open Finset Real Equiv
open scoped Classical

namespace LinearArboricity.Cut.ArcHypotheses

variable {U I : Type*} [Fintype U] [Fintype I] [Nonempty U] [Nonempty I]
    {E : U → U → Prop} {ζ t : ℝ} {A : Finset U}

theorem return_layers (h : ArcHypotheses E ζ t)
    (hx : (Aᶜ.card : ℝ) ≤ (2/ζ^12) * Fintype.card U)
    (hin : ∀ v, ((Aᶜ.filter fun u ↦ E u v).card : ℝ) ≤ 3/ζ^12 * t)
    (hout : ∀ u, ((Aᶜ.filter fun v ↦ E u v).card : ℝ) ≤ 3/ζ^12 * t)
    (B C : Finset U) (hc : C.card = B.card)
    (hm : ⌊(Fintype.card U : ℝ)/ζ^40⌋₊ ≤ B.card)
    (hB : GoodLayer E (ζ^50) t (1/ζ^4) (B.card / (Fintype.card U : ℝ)) B)
    (hC : GoodLayer (fun v u ↦ E u v) (ζ^50) t (1/ζ^4) (C.card / (Fintype.card U : ℝ)) C)
    (S : I → Finset A) (hi : Fintype.card I ≤ Fintype.card U) (hs : ∀ i, (S i).card = B.card) :
    ∃ e : Perm A, let T := fun i ↦ ((S i).image e).image Subtype.val
      let α := B.card / (Fintype.card U : ℝ)
      ∀ X Y : Finset U, (X = B ∨ ∃ i, X = T i) → (Y = C ∨ ∃ i, Y = T i) →
        Incoming E X (α * t) (4*(1/ζ^4)) ∧ Incoming (fun v u ↦ E u v) Y (α * t) (4*(1/ζ^4)) ∧
        Expands (arcs (fun u : X ↦ fun v : Y ↦ E u v))
          (unitSide X) (unitSide Y) (target ζ/64 * t * α) ∧
        ∃ f : X ≃ Y, ∀ u : X, E u (f u) := by
  let α := B.card / (Fintype.card U : ℝ)
  let β := B.card / (A.card : ℝ)
  have hn : (0 : ℝ) < Fintype.card U := by positivity
  have ha := (h.available hx).1
  obtain ⟨hl, _, hr⟩ := h.layer_fraction hm
  obtain ⟨hh, hu⟩ := h.fractions hx B.card
  have hb : β ≤ 1 := by
    obtain ⟨i⟩ := ‹Nonempty I›
    apply (div_le_one ha).mpr
    rw [← hs i]
    exact Nat.cast_le.mpr (by simpa using card_le_univ (S i))
  have hβ : 0 < β := hl.trans_le hh
  have hsize := layer_size h.large h.size hβ
    ((one_div_le_one_div_of_le hl hh).trans hr)
  have hi' : 4 * (Fintype.card I : ℝ) < exp (ζ^50) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) (by norm_num)).trans_lt h.few
  obtain ⟨he, _, he'⟩ := exclusion_small h.large
  have ht := h.start.matrix.time
  have h₁ (i) : α * Fintype.card U = (S i).card := by
    unfold α
    rw [hs, div_mul_cancel₀ _ hn.ne']
  have h₂ (i) : β * A.card = (S i).card := by
    unfold β
    rw [hs, div_mul_cancel₀ _ ha.ne']
  obtain ⟨e, he⟩ := h.start.choose_return S hi' he hl hb hr hh hu hsize h₁ h₂
    (fun v ↦ (hin v).trans (mul_le_mul_of_nonneg_right he' ht.le))
    (fun u ↦ (hout u).trans (mul_le_mul_of_nonneg_right he' ht.le))
  rw [hc] at hC
  have hd : (B.card : ℝ) = α * Fintype.card U := (div_mul_cancel₀ _ hn.ne').symm
  have h₃ := hB.endpoint h.start.matrix hl h.start.error hr hd
  have h₄ := hC.endpoint h.start.dual hl h.start.error hr
    ((congrArg (Nat.cast : ℕ → ℝ) hc).trans hd)
  refine ⟨e, fun X Y hX hY ↦ ?_⟩
  apply h.start.return_pair hl (return_small h.large)
  · rcases hX with rfl | ⟨i, rfl⟩
    · exact h₃
    · exact (he i).1
  · rcases hY with rfl | ⟨i, rfl⟩
    · exact h₄
    · exact (he i).2

end LinearArboricity.Cut.ArcHypotheses
