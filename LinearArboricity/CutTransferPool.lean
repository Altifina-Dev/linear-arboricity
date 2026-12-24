import LinearArboricity.CutTransferPoolBasic

/-! Initial mass, degree and expansion estimates for the pool array. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cut

open Body Scale

variable {V : Type*} [Fintype V] {J Q : SimpleGraph V} {X Y : Finset V} {p : V → ℝ}
    {r t M ε γ : ℝ} {d : ℕ}

theorem array_level_full (Q : SimpleGraph V) (hp : ∀ v ∈ X, 0 < p v)
    (hq : ∀ v ∈ Y, 0 < p v) (ht : 0 < t)
    (hside : ∀ u ∈ X, ∀ v, Q.Adj u v → v ∈ Y) (u : X) :
    level (array Q X Y p t) (panel Y p hq) univ u =
      Q.degree u / (t * p u) := by
  have he : Q.neighborFinset u ⊆ Y :=
    fun v hv ↦ hside _ u.property v ((mem_neighborFinset Q _ _).mp hv)
  rw [array_level Q hp hq ht, show (univ : Finset Y).image Subtype.val = Y by ext; simp,
    degIn, inter_eq_left.mpr he, card_neighborFinset_eq_degree]

theorem array_close (hp : ∀ v ∈ X, 0 < p v) (hq : ∀ v ∈ Y, 0 < p v) (ht : 0 < t)
    (hside : ∀ u ∈ X, ∀ v, Q.Adj u v → v ∈ Y)
    (he : ∀ u ∈ X, t * (p u - ε) ≤ (Q.degree u : ℝ) ∧ (Q.degree u : ℝ) ≤ t * (p u + ε))
    (hM : 0 < M) (hε : 0 ≤ ε) (hl : ∀ u ∈ X, 1 / M ≤ p u) :
    Close (array Q X Y p t) (panel X p hp) (panel Y p hq) (M * ε) := by
  intro u
  change 1 - M * ε ≤ level _ _ _ u ∧ level _ _ _ u ≤ _
  rw [array_level_full Q hp hq ht hside]
  have hu := hp _ u.property
  have hh := (div_le_iff₀ hM).mp (hl _ u.property)
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  obtain ⟨h₁, h₂⟩ := he _ u.property
  constructor <;> linarith only [h₁, h₂, mul_le_mul_of_nonneg_right hh (mul_nonneg ht.le hε)]

omit [Fintype V] in
theorem array_bounds (hp : ∀ v ∈ X, 0 < p v) (hq : ∀ v ∈ Y, 0 < p v)
    (hM : 0 < M) (hl : ∀ u ∈ X, 1 / M ≤ p u) (hl' : ∀ v ∈ Y, 1 / M ≤ p v)
    (hc : Close (transpose (array Q X Y p t)) (panel Y p hq) (panel X p hp) ε)
    (he : ε ≤ 1) (hr : 2 ≤ r) (ht : r^100 ≤ t) (hs : (Y.card : ℝ) ≤ exp r)
    (hr₁ : M^2 ≤ r) (hr₂ : 2*M ≤ r) : Bounds (array Q X Y p t) r t := by
  have rt : 0 < r := by linarith
  have tt : 0 < t := (pow_pos rt _).trans_le ht
  have hw (u : X) (v : Y) : 0 ≤ array Q X Y p t u v := by
    have := hp _ u.property
    have := hq _ v.property
    unfold array
    split <;> positivity
  refine ⟨hr, ht, by simpa using hs, hw, fun u v ↦ ?_, fun v ↦ ?_⟩
  · have hu := hp _ u.property
    have hv := hq _ v.property
    unfold array
    split
    · refine le_trans ?_ (div_le_div_of_nonneg_right hr₁ tt.le)
      rw [div_le_div_iff₀ (by positivity) tt]
      have h := mul_le_mul ((div_le_iff₀ hM).mp (hl _ u.property))
        ((div_le_iff₀ hM).mp (hl' _ v.property)) zero_le_one (by positivity)
      linarith only [mul_le_mul_of_nonneg_left h tt.le]
    · positivity
  · have hf : level (transpose (array Q X Y p t)) (panel X p hp) univ v ≤ 2 :=
      (hc v).2.trans (by linarith)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right hf hM.le).trans hr₂)
    rw [level, sum_mul]
    refine sum_le_sum fun u _ ↦ ?_
    change array Q X Y p t u v ≤ array Q X Y p t u v * p u * M
    rw [mul_assoc]
    exact le_mul_of_one_le_right (hw u v) ((div_le_iff₀ hM).mp (hl _ u.property))

theorem array_ratio (hp : ∀ v ∈ X, 0 < p v) (hq : ∀ v ∈ Y, 0 < p v) (ht : 0 < t)
    (hle : Q ≤ J) (hs : Sides J X) (h : Disjoint X Y) (hu : X ∪ Y = verts J)
    (hr : ∀ A B, Disjoint A B → A ∪ B = verts J →
      γ * min (∑ v ∈ A, p v) (∑ v ∈ B, p v) ≤ (cutSize Q A : ℝ) / t) :
    Expands (array Q X Y p t) (panel X p hp) (panel Y p hq) γ := by
  intro T S
  obtain ⟨hd, he⟩ := projected_parts h T S
  have ha := hr _ _ hd (he.trans hu)
  rw [sum_union (h.mono (project_subset _) (project_subset _)),
    sum_union (h.mono (project_subset _) (project_subset _)), across_parts hle hs h hu,
    Nat.cast_add, add_div] at ha
  simp only [panel_total, crossing, array_rect Q hp hq ht]
  convert ha using 1 <;> congr!

end LinearArboricity.Cut
