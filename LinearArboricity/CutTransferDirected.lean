import LinearArboricity.CutTransferArcs

/-!
# Consecutive directed layers

The tests use the ambient directed graph. The conclusion counts ordinary
arcs between the two selected sets and produces a perfect matching.
-/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut.Directed

variable {U : Type*} [Fintype U] {E : U → U → Prop}
    {γ ε r t α : ℝ} {S T : Finset U} (d : Directed E γ ε r t)
include d

theorem selected (ha : 0 < α) (hl : 1/α ≤ r)
    (ht : (T.card : ℝ) = α * Fintype.card U)
    (dt : Incoming E T (α * t) ε) (ds : Incoming (fun v u ↦ E u v) S (α * t) ε)
    (ct : Tests (normArcs E t) r t (layerRange U t) (fun u ↦ gain α (bits T u)))
    (cs : Tests (transpose (normArcs E t)) r t (layerRange U t) (fun u ↦ gain α (bits S u))) :
    Balanced (normArcs E t) (layer T ha) (layer S ha) ε ∧
      Expands (normArcs E t) (layer T ha) (layer S ha) (γ/64) :=
  layers d.matrix d.dual d.degrees d.expansion d.pos d.ratio d.error d.small ha hl T S ht
    (dt.layer d.matrix.time ha) (ds.layer d.matrix.time ha) ct cs

theorem consecutive (ha : 0 < α) (hl : 1/α ≤ r)
    (ht : (T.card : ℝ) = α * Fintype.card U) (hc : T.card = S.card)
    (dt : Incoming E T (α * t) ε) (ds : Incoming (fun v u ↦ E u v) S (α * t) ε)
    (ct : Tests (normArcs E t) r t (layerRange U t) (fun u ↦ gain α (bits T u)))
    (cs : Tests (transpose (normArcs E t)) r t (layerRange U t) (fun u ↦ gain α (bits S u))) :
    Expands (arcs (fun u : T ↦ fun v : S ↦ E u v)) (unitSide T) (unitSide S) (γ/64 * t * α) ∧
      ∃ e : T ≃ S, ∀ u : T, E u (e u) := by
  obtain ⟨hb, he⟩ := d.selected ha hl ht dt ds ct cs
  have hp := d.matrix.time
  have hμ := one_div_pos.mpr ha
  constructor
  · have hh (u : T) (v : S) :
        arcs (fun u : T ↦ fun v : S ↦ E u v) u v =
          t * normArcs E t ((layer T ha).row u) ((layer S ha).row v) := by
      change arcs E u v = t * (arcs E u v / t)
      rw [mul_div_cancel₀ _ hp.ne']
    have hu := he.rescale (μ := 1/α) (fun _ ↦ rfl) (fun _ ↦ rfl) hμ hp.le hh
    rwa [one_div, div_inv_eq_mul] at hu
  · have hr : 0 < r := d.matrix.pos
    have hh : ε ≤ γ / 64 := by
      linarith only [d.small, d.error, show 0 < 2/r^5 by positivity]
    obtain ⟨e, he⟩ := he.matching hb hh (by simpa using hc) hμ (fun _ ↦ rfl) (fun _ ↦ rfl)
    refine ⟨e, fun u ↦ ?_⟩
    by_contra hn
    exact he u (by simp [layer, normArcs, arcs, hn])

end LinearArboricity.Cut.Directed
