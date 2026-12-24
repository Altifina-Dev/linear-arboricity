import LinearArboricity.ClusterOccurrence
import LinearArboricity.Reversal

/-! Conclusion of Step 2 of v44 §2.4 from the no-detachment case of Theorem 2.1.
All thresholds are independent of the number of vertices. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cluster
universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {d q : ℕ} {θ γ ρ : ℝ}
  {S R : Finset (Pair V)} {D : Pair V → Finset V} {s : Pair V → ℕ}
  {M : Pair V → V → Finset V} {P : Pair V} {F : Fin q → SimpleGraph V} {r : Fin q}

/-- Numerical assumptions for the application. -/
structure Scales (θ γ ρ : ℝ) (d : ℕ) : Prop extends Large θ γ d where
  theta : θ ≤ 1 / 10
  theta_pos : 0 < θ
  positive : 0 < γ
  small : γ ≤ 1 / 20
  rho : ρ ≤ 1 / 10
  cuts : 4 * √ρ ≤ γ ^ 4

lemma Scales.need_bound (h : Scales θ γ ρ d) (hs : Selection G d θ (θ / 2) ρ S)
    (hp : P ∈ S) : (need G S d P : ℝ) ≤ γ ^ 2 * d := by
  have hh : γ ^ 4 ≤ γ ^ 2 := pow_le_pow_of_le_one h.positive.le
    (by linarith only [h.small]) (by decide)
  have he : 4 * √ρ ≤ γ ^ 2 := h.cuts.trans hh
  have hc : (P.2.card : ℝ) ≤ P.1.card := by exact_mod_cast card_le_card (hs.part P hp).subset
  have hn : need G S d P ≤ d + 1 - P.1.card := Nat.sub_le _ _
  refine (Nat.cast_le.mpr hn).trans ?_
  by_cases hu : P.1.card ≤ d + 1
  · rw [Nat.cast_sub hu, Nat.cast_add, Nat.cast_one]
    linarith only [h.additive, hc, (hs.part P hp).lower,
      mul_le_mul_of_nonneg_right he (Nat.cast_nonneg d)]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hu), Nat.cast_zero]
    positivity

lemma Scales.need_threshold (h : Scales θ γ ρ d) (hs : Selection G d θ (θ / 2) ρ S)
    (p : Plan G S d θ (threshold d γ) D s M R) (hp : P ∈ S) (hn : 0 < need G S d P) :
    (need G S d P : ℝ) ≤ γ * threshold d γ (s P) := by
  have hg := h.positive
  have hb := p.blocks P hp hn
  unfold threshold
  rw [mul_min_of_nonneg _ _ hg.le]
  apply le_min
  · linarith only [h.need_bound hs hp]
  · have h1 := h.threshold_lower (hn.trans_le hb.scale)
    have h2 : (need G S d P : ℝ) ≤ s P := by exact_mod_cast hb.scale
    have h3 := h.degree
    have h4 := Real.one_le_rpow (show (1 : ℝ) ≤ d by exact_mod_cast (show 1 ≤ d by omega))
      (show (0 : ℝ) ≤ 0.75 by norm_num)
    linarith only [h1, h2, mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (s P)),
      Nat.cast_nonneg (α := ℝ) (s P)]

/-- Candidate counts refer to the coloring just before the exchanges in Step 3. -/
structure Colored (G : SimpleGraph V) (S : Finset (Pair V)) (d : ℕ) (θ γ : ℝ)
    (D : Pair V → Finset V) (s : Pair V → ℕ) (M : Pair V → V → Finset V)
    (R : Finset (Pair V)) (F : Fin q → SimpleGraph V) (r : Fin q) : Prop
    extends Plan G S d θ (threshold d γ) D s M R where
  partition : Partitions (exterior G S) F
  occurrences : ∀ P ∈ S, ∀ i, ((∑ x ∈ P.1, (F i).degree x : ℕ) : ℝ) ≤ 10 * γ ^ 2 * d + 8
  local_bound : ∀ P ∈ S, 0 < need G S d P → ∀ i,
    ((∑ x ∈ D P, (F i).degree x : ℕ) : ℝ) ≤ 6 * γ * threshold d γ (s P)
  candidates : ∀ P ∈ R, θ ^ 2 / 3000 * d * s P ≤
    ∑ w ∈ (free S).filter (fun x => (F r).degree x ≤ 1), (loadAt (D P) (M P) w : ℝ)

/-- Step 2, using Theorem 2.1 only at the given parameters. -/
theorem step_two (h : Scales θ γ ρ d) (hs : Selection G d θ (θ / 2) ρ S)
    (hreg : G.IsRegularOfDegree d) (hcolor : ExteriorColoring V d q θ ρ)
    (hsel : SelectedAtClusters G S d θ (threshold d γ)) :
    ∃ D s M R, ∃ (F : Fin q → SimpleGraph V) (r : Fin q), Colored G S d θ γ D s M R F r := by
  obtain ⟨D, s, M, R, p⟩ := exists_plan hsel
  have hd := h.degree
  obtain ⟨F, r, hp, hl, hc⟩ := p.apply_coloring hs h.theta h.theta_pos h.rho (by omega)
    (h.threshold_pos h.positive) h.threshold_small hreg reversal hcolor
  have hb (P) (hp : P ∈ S) (i : Fin q) := p.occurrences hs h.toLarge h.positive h.small h.cuts
    (fun I hi => hl I hi i) hp
  exact ⟨D, s, M, R, F, r, p, hp, fun P hP i => (hb P hP i).1,
    fun P hP hn i => (hb P hP i).2 hn, hc⟩

lemma Colored.cut_bound (c : Colored G S d θ γ D s M R F r) (h : Scales θ γ ρ d)
    (hs : Selection G d θ (θ / 2) ρ S) (hp : P ∈ S) (i : Fin q) :
    (cutSize (F i) P.1 : ℝ) + need G S d P ≤ γ * d := by
  have he : cutSize (F i) P.1 ≤ ∑ x ∈ P.1, (F i).degree x :=
    sum_le_sum fun _ _ => card_le_card sdiff_subset
  have h1 := (Nat.cast_le.mpr he).trans (c.occurrences P hp i)
  have h2 := mul_le_mul_of_nonneg_right h.small (mul_nonneg h.positive.le (Nat.cast_nonneg d))
  linarith only [h1, h2, h.need_bound hs hp, h.additive]

lemma Colored.star_bound (c : Colored G S d θ γ D s M R F r) (h : Scales θ γ ρ d)
    (hs : Selection G d θ (θ / 2) ρ S) (hp : P ∈ S) (hn : 0 < need G S d P)
    {w : V} (hw : w ∈ stars G (free S) (D P) (threshold d γ (s P))) (i : Fin q) :
    (∑ x ∈ D P, (F i).degree x) + 3 * need G S d P + 6 < degIn (exterior G S) (D P) w := by
  obtain ⟨hf, ht⟩ := mem_filter.mp hw
  have he : (exterior G S).neighborFinset w = G.neighborFinset w := by
    ext x
    simp [exterior_adj, hf]
  rw [degIn, he]
  change _ < degIn G (D P) w
  have h1 := c.local_bound P hp hn i
  have h2 := h.need_threshold hs c.toPlan hp hn
  have h3 := mul_le_mul_of_nonneg_right h.small
    (h.threshold_pos h.positive _ (hn.trans_le (c.blocks P hp hn).scale)).le
  have h4 : (1 : ℝ) ≤ need G S d P := by exact_mod_cast hn
  have h5 : ((∑ x ∈ D P, (F i).degree x : ℕ) : ℝ) + 3 * need G S d P + 6 <
      degIn G (D P) w := by
    linarith only [h1, h2, h3, h4, ht]
  exact_mod_cast h5

end LinearArboricity.Cluster
