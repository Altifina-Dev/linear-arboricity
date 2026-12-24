import LinearArboricity.Load

/-! The four inequalities giving the final load estimate in §12. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Cycles

open Kind

universe u

variable {V : Type u} [Fintype V] {n d : ℕ} {θ : ℝ} {L T : Fin n → SimpleGraph V}
    {k : Fin n → Kind}

structure Table (L : Fin n → SimpleGraph V) (k : Fin n → Kind) (d : ℕ) (θ : ℝ)
    (τ Λ d' : ℝ) : Prop where
  tau_pos : 0 < τ
  lambda_pos : 0 < Λ
  degree : 0 < (d : ℝ)
  remainder : 0 < d'
  log_pos : 0 < log d
  log_pos' : 0 < log d'
  large_row : Row L k large ((1 + 2 / log d) * τ * d) ((1 + 0.4 * θ) * τ * d) d
  small_row : Row L k small (4 * τ ^ 2 * d) (τ ^ 2 * d * Λ ^ 260 / 100) d
  stage_row : Row L k stage d ((d : ℝ) * log d ^ 10 / 100) d
  rest_row : Row L k rest d' (d' * log d' ^ 10 / 100) d
  log_large : 2 / log d ≤ θ / 100
  lambda_large : 400 / Λ ^ 260 ≤ θ / 100
  stage_large : 100 / log d ^ 10 ≤ θ / 100
  rest_large : 100 / log d' ^ 10 ≤ θ / 100

variable {τ Λ d' : ℝ}


private theorem row_ratio {c b y : ℝ} (hb : 0 < b) (hy : 0 < y) :
    c * b / (b * y / 100) = (100 * c) / y := by
  field_simp

theorem Table.bound (h : Table L k d θ τ Λ d') (ht : Truncated L T d)
    (hθ : 0 < θ) (hθ' : θ < 1 / 10) (x : V) : load T x ≤ 1 - θ / 3 := by
  have hd := h.degree
  have hp := h.tau_pos
  have hΛ := h.lambda_pos
  have hl := h.log_pos
  have hl' := h.log_pos'
  have hd' := h.remainder
  have ha := h.large_row.estimate ht x
  have hb := h.small_row.estimate ht x
  have hc := h.stage_row.estimate ht x
  have he := h.rest_row.estimate ht x
  rw [mul_div_mul_right _ _ hd.ne', mul_div_mul_right _ _ hp.ne'] at ha
  rw [mul_assoc (4 : ℝ) (τ ^ 2), row_ratio (by positivity) (by positivity)] at hb
  norm_num only [show (100 : ℝ) * 4 = 400 by norm_num] at hb
  have ratio {b y : ℝ} (hb : 0 < b) (hy : 0 < y) : b / (b * y / 100) = 100 / y := by
    simpa using row_ratio (c := 1) hb hy
  rw [ratio hd (by positivity)] at hc
  rw [ratio hd' (by positivity)] at he
  have hlb : (1 + 2 / log d) / (1 + 0.4 * θ) ≤ 1 - θ / 3 - 3 * (θ / 100) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [h.log_large, hθ, mul_lt_mul_of_pos_left hθ' hθ]
  rw [split_load T x k]
  linarith only [ha.trans hlb, hb.trans h.lambda_large, hc.trans h.stage_large, he.trans h.rest_large]

theorem Table.budget (h : Table L k d θ τ Λ d') (ht : Truncated L T d)
    (hθ : 0 < θ) (hθ' : θ < 1 / 10)
    (hs : Pairwise fun i j => Disjoint (L i).edgeSet (L j).edgeSet)
    (hm : ∀ i x, (L i).degree x ≤ 2) : Budget T d θ := by
  refine ⟨fun i j hij =>
    (hs hij).mono (edgeSet_mono (ht.subset i)) (edgeSet_mono (ht.subset j)),
    ?_, fun i => (ht.card i).trans_le (min_le_right _ _),
    fun i x => (degree_le_of_le (ht.subset i)).trans (hm i x), h.bound ht hθ hθ'⟩
  intro i
  have hi : i ∈ family k (k i) := mem_filter.mpr ⟨mem_univ _, rfl⟩
  cases hki : k i <;> rw [hki] at hi
  · exact h.large_row.threshold.trans (h.large_row.after ht hi)
  · exact h.small_row.threshold.trans (h.small_row.after ht hi)
  · exact h.stage_row.threshold.trans (h.stage_row.after ht hi)
  · exact h.rest_row.threshold.trans (h.rest_row.after ht hi)

end LinearArboricity.Cycles
