import LinearArboricity.CutTestLayerCost
import LinearArboricity.CutTestPermutation
import LinearArboricity.CutTransferDirected

/-!
# Simultaneously choosing the directed layers, §11

Start with any prescribed sets of the requested sizes. The same
permutation acts on all sets and therefore preserves disjointness.
-/

open Finset Real Equiv
open scoped Classical

namespace LinearArboricity.Cut.Directed

variable {U I : Type*} [Fintype U] [Fintype I] {E : U → U → Prop} {γ ε r t : ℝ}

theorem choose (d : Directed E γ ε r t) (S : I → Finset U) (α : I → ℝ)
    (hi : 4 * (Fintype.card I : ℝ) < exp r)
    (ha : ∀ i, 0 < α i) (ha' : ∀ i, α i ≤ 1) (hl : ∀ i, 1/α i ≤ r)
    (ht : ∀ i, 16*r ≤ α i ^2 * ε^2 * t)
    (hm : ∀ i, α i * Fintype.card U = (S i).card) :
    ∃ e : Perm U, ∀ i, GoodLayer E r t ε (α i) ((S i).image e) ∧
      GoodLayer (fun v u ↦ E u v) r t ε (α i) ((S i).image e) := by
  let F (i) (T : Finset U) := cost E r t ε (α i) T + cost (fun v u ↦ E u v) r t ε (α i) T
  have hh (i : I) : ∑ T ∈ powersetCard (S i).card univ, F i T ≤
      (Fintype.card U).choose (S i).card * (4 * exp (-r)) := by
    have h₁ := d.indeg.cost_bound d.matrix d.error d.tol (ha i) (ha' i) (hl i) (ht i)
      (hm i) (card_le_univ _)
    have h₂ := d.outdeg.cost_bound d.dual d.error d.tol (ha i) (ha' i) (hl i) (ht i)
      (hm i) (card_le_univ _)
    unfold F
    rw [sum_add_distrib]
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  have he : ∑ _i : I, 4 * exp (-r) < 1 := by
    rw [sum_const, nsmul_eq_mul, card_univ, ← mul_assoc, mul_comm _ 4, exp_neg,
      ← div_eq_mul_inv, div_lt_one (exp_pos _)]
    exact hi
  obtain ⟨e, he⟩ := simultaneous_images S F (fun _ ↦ 4 * exp (-r)) hh he
  refine ⟨e, fun i ↦ ?_⟩
  have hu : F i ((S i).image e) < 1 := lt_of_le_of_lt (single_le_sum
    (f := fun i ↦ F i ((S i).image e))
    (fun _ _ ↦ add_nonneg (cost_nonneg _ _ _ _ _ _) (cost_nonneg _ _ _ _ _ _)) (mem_univ i)) he
  exact ⟨cost_good d.indeg (ha i) (lt_of_le_of_lt
    (le_add_of_nonneg_right (cost_nonneg _ _ _ _ _ _)) hu),
    cost_good d.outdeg (ha i) (lt_of_le_of_lt
      (le_add_of_nonneg_left (cost_nonneg _ _ _ _ _ _)) hu)⟩

omit [Fintype I] in
theorem double (d : Directed E γ ε r t) (hs : 12*(2*ε) + 2/r^5 ≤ γ / 16) :
    Directed E γ (2*ε) r t := by
  have hh {E : U → U → Prop} (h : Incoming E univ t ε) : Incoming E univ t (2*ε) := by
    intro v
    obtain ⟨hl, hr⟩ := h v
    constructor <;> linarith only [hl, hr, mul_nonneg d.matrix.time.le d.error]
  exact ⟨d.large, d.size, d.order, mul_nonneg (by norm_num) d.error, hs, d.pos,
    d.ratio, hh d.indeg, hh d.outdeg, d.cuts⟩

theorem choose_layers (d : Directed E γ ε r t) (S : I → Finset U) (α : I → ℝ)
    (hi : 4 * (Fintype.card I : ℝ) < exp r)
    (ha : ∀ i, 0 < α i) (ha' : ∀ i, α i ≤ 1) (hl : ∀ i, 1/α i ≤ r)
    (ht : ∀ i, 16*r ≤ α i ^2 * ε^2 * t)
    (hm : ∀ i, α i * Fintype.card U = (S i).card)
    (hs : 12*(2*ε) + 2/r^5 ≤ γ / 16) :
    ∃ e : Perm U, let T := fun i ↦ (S i).image e
      (∀ i, GoodLayer E r t ε (α i) (T i) ∧ GoodLayer (fun v u ↦ E u v) r t ε (α i) (T i)) ∧
      ∀ i j, α i = α j →
        Expands (arcs (fun u : T i ↦ fun v : T j ↦ E u v))
          (unitSide (T i)) (unitSide (T j)) (γ/64 * t * α i) ∧
        ∃ f : T i ≃ T j, ∀ u : T i, E u (f u) := by
  obtain ⟨e, he⟩ := d.choose S α hi ha ha' hl ht hm
  refine ⟨e, he, fun i j hij ↦ ?_⟩
  have hcard (i) : (((S i).image e).card : ℝ) = α i * Fintype.card U := by
    rw [card_image_of_injective _ e.injective, hm]
  have hc : ((S i).image e).card = ((S j).image e).card := by
    exact Nat.cast_injective (R := ℝ) ((hcard i).trans (hij ▸ hcard j).symm)
  obtain ⟨hc₁, hd₁⟩ := (he i).1
  obtain ⟨hc₂, hd₂⟩ := (he j).2
  rw [← hij] at hc₂ hd₂
  exact (d.double hs).consecutive (ha i) (hl i) (hcard i) hc hd₁ hd₂ hc₁ hc₂

end LinearArboricity.Cut.Directed
