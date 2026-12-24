import LinearArboricity.Clusters

/-!
Step 1 of v44 §2.4. Separate the vertices with at least √d neighbors in W.
If there are many, use their minimum degree as s. Otherwise discard those
vertices and take s = g. This avoids ordering the core and rounding block sizes.
-/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cluster
universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {d g s : ℕ} {θ ρ : ℝ}
  {W U K D : Finset V} {S : Finset (Finset V × Finset V)}

/-- The set D is the set called V_U in v44. -/
structure Block (G : SimpleGraph V) (W K D : Finset V) (d g s : ℕ) (θ : ℝ) : Prop where
  subset : D ⊆ K
  large : (1 - θ / 4) * d ≤ (D.card : ℝ)
  small : D.card ≤ 2 * d
  scale : g ≤ s
  lower : ∀ v ∈ D, g ≤ degIn G W v
  upper : ∀ v ∈ D, (degIn G W v : ℝ) ≤ √(d : ℝ) * s
  many : θ * d / 13 ≤ ((D.filter fun v => s ≤ degIn G W v).card : ℝ)

lemma Block.total (b : Block G W K D d g s θ) :
    (∑ v ∈ D, (degIn G W v : ℝ)) ≤ 2 * d * √(d : ℝ) * s := by
  have hc : (D.card : ℝ) ≤ 2 * d := by exact_mod_cast b.small
  have h := mul_le_mul_of_nonneg_right hc (show 0 ≤ √(d : ℝ) * s by positivity)
  have he : (∑ v ∈ D, (degIn G W v : ℝ)) ≤ (D.card : ℝ) * (√(d : ℝ) * s) := by
    simpa using sum_le_sum b.upper
  linarith only [he, h]

lemma exists_block (hreg : G.IsRegularOfDegree d) (hd : 0 < d)
    (hθ : 0 < θ) (ht : θ < 1 / 10) (hr : 12 * √ρ ≤ θ)
    (p : Part G d θ (θ / 2) ρ U K) (hg : 0 < g) (hw : ∀ v ∈ U, g ≤ degIn G W v) :
    ∃ D s, Block G W K D d g s θ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hsmall : K.card ≤ 2 * d := by
    have hc := p.core_upper.trans (mul_le_mul_of_nonneg_right (show 1 + θ ≤ 2 by
      linarith only [ht]) hd'.le)
    exact_mod_cast hc
  have hlarge : (1 - θ / 6) * d ≤ (K.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [hr]) hd'.le) p.lower
  let H := K.filter fun v => √(d : ℝ) ≤ degIn G W v
  have hH : H ⊆ K := filter_subset _ _
  by_cases hh : θ * d / 13 ≤ (H.card : ℝ)
  · have hne : H.Nonempty := card_pos.mp (by
      have hp := lt_of_lt_of_le (show 0 < θ * d / 13 by positivity) hh
      exact_mod_cast hp)
    obtain ⟨v, hv, hmin⟩ := exists_min_image H (degIn G W) hne
    refine ⟨K, degIn G W v, Subset.refl _, ?_, hsmall, hw v (p.subset (hH hv)),
      fun x hx => hw x (p.subset hx), ?_, ?_⟩
    · exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hθ]) hd'.le) hlarge
    · intro x _
      have hdeg : degIn G W x ≤ d := by
        rw [← hreg x, ← degIn_add_out G W x]
        exact Nat.le_add_right _ _
      have hmul := mul_le_mul_of_nonneg_left (mem_filter.mp hv).2 (sqrt_nonneg (d : ℝ))
      rw [Real.mul_self_sqrt hd'.le] at hmul
      exact le_trans (by exact_mod_cast hdeg) hmul
    · refine hh.trans (Nat.cast_le.mpr (card_le_card ?_))
      exact fun x hx => mem_filter.mpr ⟨hH hx, hmin x hx⟩
  · have hn := lt_of_not_ge hh
    have he : ((K \ H).card : ℝ) + H.card = K.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hH
    have hlow : (1 - θ / 4) * d ≤ ((K \ H).card : ℝ) := by
      linarith only [he, hn, hlarge, mul_pos hθ hd']
    have hsub : K \ H ⊆ K := sdiff_subset
    have hall : ∀ v ∈ K \ H, g ≤ degIn G W v := fun v hv => hw v (p.subset (hsub hv))
    refine ⟨K \ H, g, hsub, hlow, (card_le_card hsub).trans hsmall, le_rfl, hall, ?_, ?_⟩
    · intro v hv
      have hv' : (degIn G W v : ℝ) < √(d : ℝ) :=
        lt_of_not_ge fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hsub hv, h⟩)
      have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
      exact hv'.le.trans (le_mul_of_one_le_right (sqrt_nonneg _) hg')
    · rw [filter_eq_self.mpr hall]
      linarith only [hlow, mul_lt_mul_of_pos_right ht hd', hd']

/-- Stars are counted by their centers in W. -/
noncomputable def stars (G : SimpleGraph V) (W D : Finset V) (t : ℝ) :=
  W.filter fun w => t ≤ (degIn G D w : ℝ)

/-- The selected edges are oriented from D to W, with M v their ends for fixed v.
In use t is min (γd) (d^0.9 s). The proof works for every real threshold. -/
structure Selected (G : SimpleGraph V) (W D : Finset V) (M : V → Finset V)
    (d s : ℕ) (θ t : ℝ) : Prop where
  edges : ∀ v ∈ D, M v ⊆ G.neighborFinset v ∩ W
  limit : ∀ v ∈ D, (M v).card ≤ s
  light : ∀ v ∈ D, ∀ w ∈ M v, (degIn G D w : ℝ) < t
  count : θ * d / 13 * s ≤ ∑ v ∈ D, ((M v).card : ℝ)

lemma degree_sum_swap (G : SimpleGraph V) (D W : Finset V) :
    ∑ v ∈ D, degIn G W v = ∑ w ∈ W, degIn G D w := by
  simp_rw [degIn_as_sum]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => sum_congr rfl fun v _ => by simp [SimpleGraph.adj_comm]

lemma Block.initial_count (b : Block G W K D d g s θ) :
    (D.card : ℝ) * g + θ * d / 13 * ((s : ℝ) - g) ≤
      ∑ v ∈ D, ((min s (degIn G W v) : ℕ) : ℝ) := by
  have hgs : (g : ℝ) ≤ s := by exact_mod_cast b.scale
  have hbound := mul_le_mul_of_nonneg_right b.many (sub_nonneg.mpr hgs)
  have he : (D.card : ℝ) * g + ((D.filter fun v => s ≤ degIn G W v).card : ℝ) *
      ((s : ℝ) - g) = ∑ v ∈ D, ((g : ℝ) + if s ≤ degIn G W v then (s : ℝ) - g else 0) := by
    rw [sum_add_distrib, ← sum_filter]
    simp [mul_sub]
  refine le_trans (add_le_add_left hbound _) (he.le.trans (sum_le_sum ?_))
  intro v hv
  split_ifs with h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right (le_of_not_ge h), add_zero]
    exact_mod_cast b.lower v hv

end LinearArboricity.Cluster
