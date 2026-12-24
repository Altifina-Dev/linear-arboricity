import LinearArboricity.CutTransferLinks
import LinearArboricity.CutTransferLayerClaim

/-! The layers chosen in §11 satisfy the hypotheses for path mixing. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U : Type*} [Fintype U] {E : U → U → Prop} {S : Finset U}
    {ζ t δ ε : ℝ} {D : Finset (Finset U)} {n : ℕ}

omit [Fintype U] in
theorem Incoming.normalized (h : Incoming E S δ ε) (hd : 0 < δ) (v : U) :
    |(∑ u ∈ S, normArcs E δ u v) - 1| ≤ ε := by
  obtain ⟨hl, hr⟩ := h v
  rw [norm_sum, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hd, div_le_iff₀ hd]
  exact ⟨by linarith only [hl], by linarith only [hr]⟩

omit [Fintype U] in
theorem norm_nonneg (E : U → U → Prop) (hd : 0 < δ) (u v : U) : 0 ≤ normArcs E δ u v := by
  unfold normArcs arcs
  split <;> positivity

omit [Fintype U] in
theorem norm_edge (u v : U) (h : 0 < normArcs E δ u v) : E u v := by
  by_contra hn
  simp [normArcs, arcs, hn] at h

theorem ArcHypotheses.connection_layers [Nonempty U] (h : ArcHypotheses E ζ t)
    (hn : 0 < n) (hl : (Fintype.card U : ℝ)/ζ^50 ≤ n)
    (hc : ∀ S ∈ D, S.card = n)
    (ha : ∀ S ∈ D, GoodLayer E (ζ^50) t (1/ζ^4) (n/(Fintype.card U : ℝ)) S)
    (hb : ∀ S ∈ D, GoodLayer (fun v u ↦ E u v) (ζ^50) t (1/ζ^4)
      (n/(Fintype.card U : ℝ)) S) :
    Layers (normArcs E (n/(Fintype.card U : ℝ)*t)) ζ n D := by
  have hp := h.pos
  have ht := h.start.matrix.time
  have hu : (0 : ℝ) < Fintype.card U := by positivity
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hα := div_pos hn' hu
  have hδ := mul_pos hα ht
  have hs : 1 / (n/(Fintype.card U : ℝ)) ≤ ζ^50 := by
    rw [div_le_iff₀ hα, ← mul_div_assoc, le_div_iff₀ hu]
    linarith only [(div_le_iff₀ (pow_pos hp _)).mp hl]
  refine ⟨hn, hc, norm_nonneg E hδ, fun S hS ↦ (hb S hS).2.normalized hδ,
    fun S hS ↦ (ha S hS).2.normalized hδ, ?_⟩
  intro S hS T hT
  have he := h.start.double (by
    linarith only [layer_small h.large, one_div_pos.mpr (pow_pos hp 4),
      show 0 < 20/ζ^12 by positivity])
  have hh : (S.card : ℝ) = n/(Fintype.card U : ℝ)*Fintype.card U := by
    rw [hc _ hS, div_mul_cancel₀ _ hu.ne']
  have hx := (he.consecutive hα hs hh ((hc _ hS).trans (hc _ hT).symm)
    (ha _ hS).2 (hb _ hT).2 (ha _ hS).1 (hb _ hT).1).1
  have hd := hx.raw (D := part (normArcs E (n/(Fintype.card U : ℝ)*t)) S T)
    (fun _ ↦ rfl) (fun _ ↦ rfl) hδ (fun _ _ ↦ rfl)
  convert hd using 1
  unfold rate
  field_simp

end LinearArboricity.Cut
