import LinearArboricity.CutTransferExclude
import LinearArboricity.CutTransferLayerClaim

/-! A common condition on the end layers and the interior return layers. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

universe u

variable {U : Type u} [Fintype U] {E : U → U → Prop} {γ ε r t α : ℝ} {S T : Finset U}

structure ReturnSide (E : U → U → Prop) (r t ε : ℝ) (ha : 0 < α) (T : Finset U) : Prop where
  size : (T.card : ℝ) = α * Fintype.card U
  degrees : Incoming E T (α * t) (4*ε)
  cuts : ∀ {Y : Type u} [Fintype Y] (R : Side U Y), total R univ ≤ layerRange U t * √t →
    Change (normArcs E t) (unitSide U) (layer T ha) R (2/r^5 + 6*ε)

omit [Fintype U] in
theorem Incoming.weaken {μ ε' : ℝ} (h : Incoming E T μ ε)
    (hp : 0 ≤ μ) (he : ε ≤ ε') : Incoming E T μ ε' := by
  intro v
  obtain ⟨hl, hr⟩ := h v
  constructor <;> linarith only [hl, hr, mul_le_mul_of_nonneg_left he hp]

theorem GoodLayer.endpoint (h : GoodLayer E r t ε α T) (w : Bounds (normArcs E t) r t)
    (ha : 0 < α) (he : 0 ≤ ε) (hr : 1/α ≤ r) (ht : (T.card : ℝ) = α * Fintype.card U) :
    ReturnSide E r t ε ha T := by
  refine ⟨ht, h.2.weaken (mul_nonneg ha.le w.time.le) (by linarith), ?_⟩
  intro Y _ R hm S
  refine (layer_change w ha hr hm T h.1 S).trans ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (total_nonneg _ _)

theorem Directed.return_pair (d : Directed E γ ε r t) (ha : 0 < α)
    (hs : 12*(4*ε) + (2/r^5 + 6*ε) ≤ γ / 16)
    (dt : ReturnSide E r t ε ha T) (ds : ReturnSide (fun v u ↦ E u v) r t ε ha S) :
    Incoming E T (α * t) (4*ε) ∧ Incoming (fun v u ↦ E u v) S (α * t) (4*ε) ∧
    Expands (arcs (fun u : T ↦ fun v : S ↦ E u v)) (unitSide T) (unitSide S) (γ/64 * t * α) ∧
      ∃ e : T ≃ S, ∀ u : T, E u (e u) := by
  have hp := d.matrix.time
  have he := d.error
  have hr := d.matrix.pos
  have d₁ := (d.indeg.weaken hp.le (by linarith : ε ≤ 4*ε)).close hp
  have d₂ := (d.outdeg.weaken hp.le (by linarith : ε ≤ 4*ε)).close hp
  have hb₀ : Balanced (normArcs E t) (unitSide U) (unitSide U) (4*ε) := ⟨d₂, d₁⟩
  have h₁ := dt.degrees.layer hp ha
  have h₂ := ds.degrees.layer hp ha
  have hb₁ : Balanced (normArcs E t) (layer T ha) (unitSide U) (4*ε) :=
    ⟨fun x ↦ d₂ x.val, h₁.close _⟩
  have hb₂ : Balanced (normArcs E t) (layer T ha) (layer S ha) (4*ε) :=
    ⟨h₂.close _, h₁.close _⟩
  have hh : (Fintype.card U : ℝ) ≤ layerRange U t * √t := by
    refine le_trans ?_ ((div_le_iff₀ (sqrt_pos.mpr hp)).mp (Nat.le_ceil _))
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)
  have ht' : total (layer T ha) univ ≤ layerRange U t * √t := by
    rw [layer_total, dt.size, mul_one_div, mul_comm α, mul_div_cancel_right₀ _ ha.ne']
    exact hh
  have hu : total (unitSide U) univ ≤ layerRange U t * √t := by
    rw [constant_total (μ := 1) (fun _ ↦ rfl), card_univ, mul_one]
    exact hh
  have hx := two_sides d.matrix.nonneg d.pos d.ratio (by positivity) (by positivity) hs
    hb₀ hb₁ hb₂ (dt.cuts _ hu) (ds.cuts _ ht') d.expansion
  have hc : T.card = S.card := Nat.cast_injective (R := ℝ) (dt.size.trans ds.size.symm)
  have hμ := one_div_pos.mpr ha
  refine ⟨dt.degrees, ds.degrees, ?_, ?_⟩
  · have hh (u : T) (v : S) :
        arcs (fun u : T ↦ fun v : S ↦ E u v) u v =
          t * normArcs E t ((layer T ha).row u) ((layer S ha).row v) := by
      change arcs E u v = t * (arcs E u v / t)
      rw [mul_div_cancel₀ _ hp.ne']
    have hv := hx.rescale (μ := 1/α) (fun _ ↦ rfl) (fun _ ↦ rfl) hμ hp.le hh
    rwa [one_div, div_inv_eq_mul] at hv
  · have hh : 4*ε ≤ γ / 64 := by
      linarith only [hs, he, show 0 < 2/r^5 by positivity]
    obtain ⟨e, he'⟩ := hx.matching hb₂ hh (by simpa using hc) hμ (fun _ ↦ rfl) (fun _ ↦ rfl)
    refine ⟨e, fun u ↦ ?_⟩
    by_contra hn
    exact he' u (by simp [layer, normArcs, arcs, hn])

end LinearArboricity.Cut
