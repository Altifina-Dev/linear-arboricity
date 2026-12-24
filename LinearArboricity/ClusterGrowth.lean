import LinearArboricity.ClusterCore

/-! A cut bound that also pays for vertices added after a core is chosen. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cluster
universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {d : ℕ} {θ β ρ : ℝ} {U K : Finset V}

/-- A cluster with its core. The last inequality accounts for the entire growth. -/
structure Part (G : SimpleGraph V) (d : ℕ) (θ β ρ : ℝ) (U K : Finset V) : Prop where
  subset : K ⊆ U
  lower : (1 - 2 * √ρ) * d ≤ (K.card : ℝ)
  core_upper : (K.card : ℝ) ≤ (1 + θ) * d
  minimum : ∀ x ∈ U, (1 - β) * d ≤ (degIn G U x : ℝ)
  external : ∀ x ∈ K, ((G.neighborFinset x \ U).card : ℝ) ≤ 3 * √ρ * d
  budget : (cutSize G U : ℝ) + 4 / 5 * d * ((U.card : ℝ) - K.card) ≤ 4 * √ρ * d ^ 2

lemma Part.core_nonempty (p : Part G d θ β ρ U K) (h : Bounds G d θ β ρ) : K.Nonempty := by
  have ha : 0 < 1 - 2 * √ρ := by linarith only [h.root, h.beta]
  have hb := lt_of_lt_of_le (mul_pos ha h.dpos) p.lower
  exact card_pos.mp (by exact_mod_cast hb)

lemma Part.cut (p : Part G d θ β ρ U K) :
    (cutSize G U : ℝ) ≤ 4 * √ρ * d ^ 2 := by
  have hc : (K.card : ℝ) ≤ U.card := by exact_mod_cast card_le_card p.subset
  exact le_trans (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (sub_nonneg.mpr hc))) p.budget

lemma Part.upper (p : Part G d θ β ρ U K) (hd : 0 < d) :
    (U.card : ℝ) ≤ (1 + θ + 5 * √ρ) * d := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  apply le_of_mul_le_mul_right _ hp
  have hn : (0 : ℝ) ≤ cutSize G U := Nat.cast_nonneg _
  linarith only [p.budget, hn, mul_le_mul_of_nonneg_right p.core_upper hp.le]

lemma part_core (h : Bounds G d θ β ρ) {X : Finset V}
    (hs : (X.card : ℝ) ≤ (1 + θ) * d) (hx : ¬ Sparse G d ρ X) :
    Part G d θ β ρ (core G d ρ X) (core G d ρ X) := by
  have hu : ((core G d ρ X).card : ℝ) ≤ (1 + θ) * d := by
    exact le_trans (by exact_mod_cast card_le_card (core_subset G d ρ X)) hs
  refine ⟨Subset.refl _, core_lower h hx, hu, ?_, fun _ hv => core_out h hs hx hv, ?_⟩
  · intro x hv
    have h1 := core_out h hs hx hv
    have h2 := mul_le_mul_of_nonneg_right h.root h.dpos.le
    linarith only [h1, h2, external_add h (core G d ρ X) x]
  · have hc : (cutSize G (core G d ρ X) : ℝ) ≤
        (core G d ρ X).card * (3 * √ρ * d) := by
      rw [cutSize, Nat.cast_sum]
      simpa using sum_le_sum (s := core G d ρ X) (fun _ hv => core_out h hs hx hv)
    have hu' : ((core G d ρ X).card : ℝ) ≤ 4 / 3 * d :=
      hu.trans (mul_le_mul_of_nonneg_right (by linarith only [h.theta]) h.dpos.le)
    linarith only [hc, mul_le_mul_of_nonneg_right hu'
      (show 0 ≤ 3 * √ρ * d by positivity)]

lemma part_of_prescribed (h : Bounds G d θ β ρ) {X : Finset V} (hne : X.Nonempty)
    (hs : (X.card : ℝ) ≤ (1 + θ) * d)
    (hmin : ∀ x ∈ X, (1 - ρ) * d < (degIn G X x : ℝ)) :
    Part G d θ β ρ X X := by
  have hx : ¬ Sparse G d ρ X := by
    rw [sparse_iff, not_le]
    simpa [mul_comm] using sum_lt_sum_of_nonempty hne hmin
  simpa only [core_of_min_degree h hmin] using part_core h hs hx

lemma Part.grow (p : Part G d θ β ρ U K) (h : Bounds G d θ β ρ)
    {w : V} (hw : w ∉ U) (hneigh : (1 - β) * d ≤ (degIn G U w : ℝ)) :
    Part G d θ β ρ (insert w U) K := by
  have hs : U ⊆ insert w U := subset_insert w U
  refine ⟨Subset.trans p.subset hs, p.lower, p.core_upper, ?_, ?_, ?_⟩
  · intro x hx
    refine le_trans ?_ (show (degIn G U x : ℝ) ≤ degIn G (insert w U) x by
      exact_mod_cast degIn_mono G hs x)
    rcases mem_insert.mp hx with rfl | hx'
    · exact hneigh
    · exact p.minimum _ hx'
  · intro x hx
    have hs' : G.neighborFinset x \ insert w U ⊆ G.neighborFinset x \ U :=
      sdiff_subset_sdiff (Subset.refl _) hs
    exact le_trans (by exact_mod_cast card_le_card hs') (p.external x hx)
  · have e := congrArg (fun n : ℕ => (n : ℝ)) (cutSize_insert G U hw)
    rw [h.regular w] at e
    push_cast at e
    rw [card_insert_of_notMem hw, Nat.cast_add, Nat.cast_one]
    linarith only [e, p.budget, hneigh, mul_le_mul_of_nonneg_right h.beta h.dpos.le]

end LinearArboricity.Cluster
