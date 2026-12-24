import LinearArboricity.ChoiceConcentrate
import LinearArboricity.ChoiceUniform

/-! Selection with deletion of close pairs in §9.1.4. The neighborhoods
here are closed conflict neighborhoods of eligible edges. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Transfer

open LocalLemma Sampling

variable {E : Type*} [Fintype E] {N : E → Finset E} {ψ : E → ℝ} {D : ℝ}

structure Neighbors (N : E → Finset E) (D : ℝ) : Prop where
  size : 40 ≤ D
  self : ∀ i, i ∈ N i
  symm : ∀ i j, i ∈ N j → j ∈ N i
  card : ∀ i, ((N i).card : ℝ) ≤ D ^ 2 / 2

structure Test (ψ : E → ℝ) (D : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ ψ i
  small : ∀ i, ψ i ≤ 1 / D ^ 10
  lo : 1 / 10 ≤ ∑ i, ψ i
  hi : ∑ i, ψ i ≤ 1

def isolated (N : E → Finset E) (x : E → Bool) (i : E) :=
  x i = true ∧ ∀ j ∈ N i, j ≠ i → x j ≠ true

noncomputable def gain (N : E → Finset E) (ψ : E → ℝ) (x : E → Bool) :=
  ∑ e, if isolated N x e then ψ e else 0

noncomputable def trials (N : E → Finset E) (ψ : E → ℝ) :=
  (univ.filter (fun i => 0 < ψ i)).biUnion N

noncomputable def influence (N : E → Finset E) (ψ : E → ℝ) (i : E) :=
  ∑ e ∈ N i, ψ e

omit [Fintype E] in
lemma Neighbors.equal (h : Neighbors N D) {x y : E → Bool} {i : E}
    (he : ∀ j ∈ N i, x j = y j) : isolated N x i ↔ isolated N y i := by
  unfold isolated
  rw [he i (h.self i)]
  exact and_congr_right fun _ => forall_congr' fun j =>
    forall_congr' fun hj => by rw [he j hj]

lemma Neighbors.read (h : Neighbors N D) (a : Test ψ D) :
    Reads (gain N ψ) (trials N ψ) := by
  intro x y he
  refine sum_congr rfl fun i _ => ?_
  by_cases hp : 0 < ψ i
  · have hh : isolated N x i ↔ isolated N y i :=
      h.equal (fun j hj => he _ (mem_biUnion.mpr
        ⟨i, mem_filter.mpr ⟨mem_univ _, hp⟩, hj⟩))
    simp only [hh]
  · simp [le_antisymm (not_lt.mp hp) (a.nonneg i)]

lemma Neighbors.changes (h : Neighbors N D) (a : Test ψ D) :
    Changes (gain N ψ) (trials N ψ) (influence N ψ) := by
  intro i _ x y he
  unfold gain influence
  rw [← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  have hh : ∑ e ∈ N i, ψ e = ∑ e, if e ∈ N i then ψ e else 0 := by
    rw [← sum_filter]
    congr 1
    ext; simp
  rw [hh]
  refine sum_le_sum fun e _ => ?_
  by_cases hn : e ∈ N i
  · rw [if_pos hn]
    by_cases h1 : isolated N x e <;> by_cases h2 : isolated N y e <;>
      simp [h1, h2, a.nonneg e, abs_of_nonneg (a.nonneg e)]
  · have he' : isolated N x e ↔ isolated N y e := h.equal (fun j hj =>
      he _ (fun h' => hn (h.symm _ _ (h' ▸ hj))))
    simp [he', hn]

lemma Neighbors.influence_le (h : Neighbors N D) (a : Test ψ D) (i : E) :
    0 ≤ influence N ψ i ∧ influence N ψ i ≤ 1 / D ^ 8 := by
  have hp : 0 < D := by linarith only [h.size]
  refine ⟨sum_nonneg fun j _ => a.nonneg j, le_trans (sum_le_sum
    (s := N i) fun j _ => a.small j) ?_⟩
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (h.card i) (pow_nonneg hp.le 8),
    pow_nonneg hp.le 10]

lemma Neighbors.influence_sum (h : Neighbors N D) (a : Test ψ D) :
    ∑ i ∈ trials N ψ, influence N ψ i ≤ D ^ 2 := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun i _ _ => (h.influence_le a i).1)) ?_
  have he (i) : influence N ψ i = ∑ e, if i ∈ N e then ψ e else 0 := by
    rw [← sum_filter]
    have hh : univ.filter (fun e => i ∈ N e) = N i := by
      ext e
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨h.symm _ _, h.symm _ _⟩
    rw [hh]
    rfl
  simp_rw [he]
  rw [sum_comm]
  refine le_trans (b := ∑ e, D ^ 2 * ψ e) (sum_le_sum ?_) ?_
  · intro e _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hh : univ.filter (fun i => i ∈ N e) = N e := by ext; simp
    rw [hh]
    exact mul_le_mul_of_nonneg_right (by linarith only [h.card e, sq_nonneg D]) (a.nonneg e)
  · rw [← mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg D) a.hi

end LinearArboricity.Transfer
