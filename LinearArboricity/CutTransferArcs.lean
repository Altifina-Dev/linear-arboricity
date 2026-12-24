import LinearArboricity.CutTransferScale

/-! Degree conditions for the directed graph and a chosen layer in §11. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U V : Type*} [Fintype U] [Fintype V] {E : U → V → Prop}
    {γ ε r t α : ℝ} {S : Finset U}

noncomputable def arcs (E : U → V → Prop) (u : U) (v : V) : ℝ :=
  if E u v then 1 else 0

noncomputable def normArcs (E : U → V → Prop) (t : ℝ) (u : U) (v : V) : ℝ :=
  arcs E u v / t

def Incoming (E : U → V → Prop) (T : Finset U) (ρ ε : ℝ) :=
  ∀ v, ρ * (1-ε) ≤ ((T.filter fun u ↦ E u v).card : ℝ) ∧
    ((T.filter fun u ↦ E u v).card : ℝ) ≤ ρ * (1+ε)

omit [Fintype U] [Fintype V] in
theorem norm_sum (E : U → V → Prop) (t : ℝ) (T : Finset U) (v : V) :
    ∑ u ∈ T, normArcs E t u v = ((T.filter fun u ↦ E u v).card : ℝ) / t := by
  simp [normArcs, arcs, div_eq_mul_inv, ← sum_filter]

omit [Fintype V] in
theorem Incoming.close (a : Incoming E univ t ε) (ht : 0 < t) :
    Close (transpose (normArcs E t)) (unitSide V) (unitSide U) ε := by
  intro v
  simp only [level, unitSide, id_eq, transpose, mul_one, norm_sum]
  obtain ⟨hl, hr⟩ := a v
  rw [le_div_iff₀ ht, div_le_iff₀ ht]
  exact ⟨by linarith only [hl], by linarith only [hr]⟩

omit [Fintype V] in
theorem Incoming.layer (a : Incoming E S (α * t) ε) (ht : 0 < t) (ha : 0 < α) :
    DegreeControl (normArcs E t) (Cut.layer S ha) ε := by
  refine layer_control S ha fun v ↦ ?_
  rw [norm_sum, le_div_iff₀ ht, div_le_iff₀ ht]
  obtain ⟨hl, hr⟩ := a v
  exact ⟨by linarith only [hl], by linarith only [hr]⟩

theorem Incoming.bounds (a : Incoming E univ t ε) (he : ε ≤ 1) (hr : 2 ≤ r)
    (ht : r^100 ≤ t) (hn : (Fintype.card V : ℝ) ≤ exp r) :
    Bounds (normArcs E t) r t := by
  have hp := (pow_pos (by linarith only [hr] : 0 < r) 100).trans_le ht
  refine ⟨hr, ht, hn, fun u v ↦ ?_, fun u v ↦ ?_, fun v ↦ ?_⟩
  · unfold normArcs arcs
    split <;> positivity
  · refine div_le_div_of_nonneg_right ?_ hp.le
    unfold arcs
    split <;> linarith only [hr]
  · rw [norm_sum, div_le_iff₀ hp]
    refine (a v).2.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [he, hr]) hp.le

omit [Fintype U] [Fintype V] in
theorem norm_swap (E : U → V → Prop) (t : ℝ) :
    transpose (normArcs E t) = normArcs (fun v u ↦ E u v) t := rfl

structure Directed (E : U → U → Prop) (γ ε r t : ℝ) : Prop where
  large : 2 ≤ r
  size : r^100 ≤ t
  order : (Fintype.card U : ℝ) ≤ exp r
  error : 0 ≤ ε
  small : 12*ε + 2/r^5 ≤ γ / 16
  pos : 0 < γ
  ratio : γ ≤ 1
  indeg : Incoming E univ t ε
  outdeg : Incoming (fun v u ↦ E u v) univ t ε
  cuts : Expands (arcs E) (unitSide U) (unitSide U) (γ * t)

namespace Directed

variable {E : U → U → Prop} (d : Directed E γ ε r t)
include d

theorem tol : ε ≤ 1 := by
  have hr : 0 < r := by linarith only [d.large]
  linarith only [d.small, d.ratio, show 0 < 2/r^5 by positivity]

theorem matrix : Bounds (normArcs E t) r t :=
  d.indeg.bounds d.tol d.large d.size d.order

theorem dual : Bounds (transpose (normArcs E t)) r t :=
  d.outdeg.bounds d.tol d.large d.size d.order

theorem degrees : Balanced (normArcs E t) (unitSide U) (unitSide U) ε :=
  ⟨d.outdeg.close d.matrix.time, d.indeg.close d.matrix.time⟩

theorem expansion : Expands (normArcs E t) (unitSide U) (unitSide U) γ := by
  have hh := d.cuts.raw (D := normArcs E t) (fun _ ↦ rfl) (fun _ ↦ rfl) d.matrix.time
    (fun _ _ ↦ rfl)
  rwa [mul_div_cancel_right₀ _ d.matrix.time.ne'] at hh

end Directed
end LinearArboricity.Cut
