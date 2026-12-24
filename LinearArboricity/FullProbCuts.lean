import LinearArboricity.CutTest

/-! The quantitative cut and sampling lemmas of §3.5–3.6. A lower
bound on a cut ratio is expressed using the two positive masses.
This also gives the vacuous interpretation for a graph with no cut. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.FullProb

open Cut

variable {U V X Y Z : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y] [Fintype Z]
    {W : U → V → ℝ} {γ ε δ r t : ℝ} {L : Side U X} {R : Side V Y} {L' : Side U Z}

noncomputable def weighted_degree (W : U → V → ℝ) (L : Side U X) (R : Side V Y) (x : X) :=
  L.mass x * level W R univ (L.row x)

def RegularSide (W : U → V → ℝ) (L : Side U X) (R : Side V Y) (ε : ℝ) :=
  ∀ x, (1-ε)*L.mass x ≤ weighted_degree W L R x ∧ weighted_degree W L R x ≤ (1+ε)*L.mass x

def CutRatio (W : U → V → ℝ) (L : Side U X) (R : Side V Y) (γ : ℝ) :=
  ∀ T S, 0 < total L T + total R S → 0 < total L Tᶜ + total R Sᶜ →
    γ ≤ crossing W L R T S / min (total L T + total R S) (total L Tᶜ + total R Sᶜ)

omit [Fintype U] [Fintype V] [Fintype X] in
lemma close (h : RegularSide W L R ε) : Close W L R ε := by
  intro x
  have hh := h x
  rw [weighted_degree,mul_comm (L.mass x)] at hh
  exact ⟨le_of_mul_le_mul_right hh.1 (L.pos x),le_of_mul_le_mul_right hh.2 (L.pos x)⟩

omit [Fintype U] [Fintype V] in
lemma cut_ratio_iff (hw : ∀ u v, 0 ≤ W u v) : CutRatio W L R γ ↔ Expands W L R γ := by
  refine ⟨fun h T S => ?_,fun h T S ha hb => (le_div_iff₀ (lt_min ha hb)).mpr (h T S)⟩
  have hn : 0 ≤ crossing W L R T S :=
    add_nonneg (rect_nonneg hw _ _ _ _) (rect_nonneg hw _ _ _ _)
  have ha := add_nonneg (total_nonneg L T) (total_nonneg R S)
  have hb := add_nonneg (total_nonneg L Tᶜ) (total_nonneg R Sᶜ)
  rcases ha.eq_or_lt with he|ha
  · rw [← he,min_eq_left hb,mul_zero]
    exact hn
  rcases hb.eq_or_lt with he|hb
  · rw [← he,min_eq_right ha.le,mul_zero]
    exact hn
  exact (le_div_iff₀ (lt_min ha hb)).mp (h T S ha hb)

/-- Lemma 3.10, with masses allowed to vary among copies of a row. -/
theorem changing_side (hw : ∀ u v, 0 ≤ W u v) (hg : 0 < γ) (hg' : γ ≤ 1)
    (he : 0 ≤ ε) (hd : 0 ≤ δ) (hsmall : 12*ε + δ ≤ γ / 2)
    (hl : RegularSide W L R ε) (hr : RegularSide (transpose W) R L ε)
    (hl' : RegularSide W L' R ε) (hr' : RegularSide (transpose W) R L' ε)
    (hc : ∀ S, |∑ u, (grouped L' univ u - grouped L univ u) *
      phi (∑ v, W u v * grouped R S v)| ≤ δ * ∑ v, grouped R S v)
    (h : CutRatio W L R γ) : CutRatio W L' R (γ / 8) := by
  apply (cut_ratio_iff hw).mpr
  refine changing_rows hw hg hg' he hd hsmall ⟨close hl,close hr⟩ ⟨close hl',close hr'⟩ ?_
    ((cut_ratio_iff hw).mp h)
  intro S
  simpa only [response,grouped_level,grouped_sum] using hc S

/-- Lemma 3.11 for r at least two. Only the column count is used. -/
theorem sampling (hr : 2 ≤ r) (ht : r^100 ≤ t) (hn : (Fintype.card V:ℝ) ≤ exp r)
    (hw : ∀ u v, 0 ≤ W u v) (hs : ∀ v, ∑ u, W u v ≤ r) (he : ∀ u v, W u v ≤ r/t) :
    ∃ C : ℕ → Finset (U → ℝ),
      (∀ k : ℕ, ((C k).card:ℝ) ≤ exp (2*r*k) ∧ ∀ g ∈ C k,
        (∀ u, 0 ≤ g u ∧ g u ≤ 3) ∧ ((univ.filter fun u => g u ≠ 0).card:ℝ) ≤ 2*r*k*√t) ∧
      ∀ (m : ℕ) (ξ : U → ℝ), (∀ u, |ξ u| ≤ r) →
        (∀ k : ℕ, 0 < k → k ≤ m → ∀ g ∈ C k, |∑ u, g u*ξ u| ≤ 1/r^6 * k * √t) →
        ∀ s : V → ℝ, (∀ v, 0 ≤ s v) → ∑ v, s v ≤ m * √t →
          |∑ u, ξ u * phi (∑ v, W u v * s v)| ≤ 2/r^5 * ∑ v, s v := by
  have b : Bounds W r t := ⟨hr,ht,hn,hw,he,hs⟩
  exact ⟨vectors W t,fun k => ⟨b.vectors_card k,fun _ hg => b.vector_bounds hg⟩,
    fun _ _ hξ htest _ hs hm => b.all_tests hξ htest hs hm⟩

end LinearArboricity.FullProb
