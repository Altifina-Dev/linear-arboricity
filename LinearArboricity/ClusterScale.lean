import LinearArboricity.ClusterColoring

/-! Explicit eventual numerical estimates for the thresholds in Step 2. -/

open Real

namespace LinearArboricity.Cluster

variable {θ γ : ℝ} {d : ℕ}

noncomputable def threshold (d : ℕ) (γ : ℝ) (s : ℕ) : ℝ :=
  min (γ * d) ((d : ℝ) ^ (0.9 : ℝ) * s)

structure Large (θ γ : ℝ) (d : ℕ) : Prop where
  degree : 30 ≤ d
  layers : 100 ≤ θ * (d : ℝ) ^ (0.06 : ℝ)
  scale : 12 ≤ γ * (d : ℝ) ^ (0.15 : ℝ)
  additive : 4 ≤ γ ^ 2 * d

lemma eventually_large (hθ : 0 < θ) (hγ : 0 < γ) :
    ∃ D : ℕ, ∀ d ≥ D, Large θ γ d := by
  obtain ⟨A, hA⟩ := exists_nat_gt ((100 / θ) ^ (0.06 : ℝ)⁻¹)
  obtain ⟨B, hB⟩ := exists_nat_gt ((12 / γ) ^ (0.15 : ℝ)⁻¹)
  obtain ⟨C, hC⟩ := exists_nat_gt (4 / γ ^ 2)
  refine ⟨max (max A B) (max C 30), fun d hd => ?_⟩
  obtain ⟨⟨ha, hb⟩, hc, h⟩ := (max_le_iff.mp hd).imp max_le_iff.mp max_le_iff.mp
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [mul_comm, ← div_le_iff₀ hθ,
      ← Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num)]
    exact hA.le.trans (by exact_mod_cast ha)
  · rw [mul_comm, ← div_le_iff₀ hγ,
      ← Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num)]
    exact hB.le.trans (by exact_mod_cast hb)
  · rw [mul_comm, ← div_le_iff₀ (sq_pos_of_pos hγ)]
    exact hC.le.trans (by exact_mod_cast hc)

lemma Large.positive (h : Large θ γ d) : (0 : ℝ) < d := by
  have hd := h.degree
  exact_mod_cast (show 0 < d by omega)

lemma Large.threshold_pos (h : Large θ γ d) (hγ : 0 < γ) (s : ℕ) (hs : 0 < s) :
    0 < threshold d γ s := by
  have hd := h.positive
  unfold threshold
  positivity

lemma Large.threshold_small (h : Large θ γ d) (s : ℕ) :
    (d : ℝ) ^ (0.04 : ℝ) * threshold d γ s ≤ θ * d * s / 100 := by
  refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) ?_
  have h1 := mul_le_mul_of_nonneg_right h.layers
    (show (0 : ℝ) ≤ (d : ℝ) ^ (0.04 : ℝ) * ((d : ℝ) ^ (0.9 : ℝ) * s) by positivity)
  have he : (d : ℝ) ^ (0.06 : ℝ) * ((d : ℝ) ^ (0.04 : ℝ) * (d : ℝ) ^ (0.9 : ℝ)) = d := by
    rw [← Real.rpow_add h.positive, ← Real.rpow_add h.positive,
      show (0.06 : ℝ) + (0.04 + 0.9) = 1 by norm_num, Real.rpow_one]
  linarith only [h1, congrArg (fun z : ℝ => θ * z * s) he]

lemma Large.threshold_lower (h : Large θ γ d) {s : ℕ} (hs : 0 < s) :
    8 * (d : ℝ) ^ (0.75 : ℝ) * s + 4 ≤ γ * ((d : ℝ) ^ (0.9 : ℝ) * s) := by
  have hd := h.degree
  have hx : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have h1 := mul_le_mul_of_nonneg_right h.scale
    (show (0 : ℝ) ≤ (d : ℝ) ^ (0.75 : ℝ) * s by positivity)
  have he : (d : ℝ) ^ (0.15 : ℝ) * (d : ℝ) ^ (0.75 : ℝ) = (d : ℝ) ^ (0.9 : ℝ) := by
    rw [← Real.rpow_add h.positive, show (0.15 : ℝ) + 0.75 = 0.9 by norm_num]
  have h2 := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hx (show (0 : ℝ) ≤ 0.75 by norm_num)) (show (1 : ℝ) ≤ s by exact_mod_cast hs)
  linarith only [h1, h2, congrArg (fun z : ℝ => γ * z * s) he]

end LinearArboricity.Cluster
