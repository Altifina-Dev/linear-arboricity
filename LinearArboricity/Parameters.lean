import LinearArboricity.Clusters
import LinearArboricity.ExtensionCross
import LinearArboricity.Minimum

/-! The numerical estimates and concluding implications in §2.4.
All thresholds are independent of the order of the graph. -/

open Finset Real
open scoped Classical

namespace LinearArboricity

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {d q : ℕ}
    {η θ γ ρ : ℝ} {S : Finset (Finset V × Finset V)} {U K : Finset V}

structure Parameters (θ γ ρ : ℝ) : Prop where
  theta : θ ≤ 1 / 20
  gamma : γ ≤ θ
  positive : 0 < γ
  rho : 0 < ρ
  small : 100 * √ρ ≤ γ

theorem Parameters.rho_bound (h : Parameters θ γ ρ) : ρ ≤ (θ / 2) ^ 2 / 9 := by
  have he : 6 * √ρ ≤ θ := by linarith only [h.small, h.gamma, Real.sqrt_nonneg ρ]
  have hs := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow, Real.sq_sqrt h.rho.le] at hs
  linarith only [hs]

theorem Parameters.choose_clusters (h : Parameters θ γ ρ) (hr : G.IsRegularOfDegree d)
    (hd : 0 < d) : ∃ S, Cluster.Selection G d θ (θ / 2) ρ S :=
  Cluster.exists_clusters hr hd (by linarith only [h.theta])
    (by linarith only [h.gamma, h.positive]) (by linarith only [h.theta]) h.rho h.rho_bound

theorem Cluster.Selection.project_disjoint (hs : Cluster.Selection G d θ (θ / 2) ρ S) :
    ((S.image Prod.fst) : Set (Finset V)).PairwiseDisjoint id := by
  intro U hU W hW hne
  obtain ⟨P, hp, rfl⟩ := mem_image.mp hU
  obtain ⟨Q, hq, rfl⟩ := mem_image.mp hW
  exact hs.disjoint hp hq (fun e => hne (congrArg Prod.fst e))

theorem Cluster.Part.requirements (p : Cluster.Part G d θ (θ / 2) ρ U K)
    (h : Parameters θ γ ρ) (hr : G.IsRegularOfDegree d) (hd : 0 < d)
    (hη : 2 * θ ≤ η) : ClusterRequirements G U d η := by
  constructor
  · exact (p.upper hd).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hη, h.small, h.gamma, h.positive]) (Nat.cast_nonneg d))
  · intro x hx
    refine ⟨hr x, ?_⟩
    exact (mul_le_mul_of_nonneg_right (by linarith only [hη, h.gamma, h.positive] :
      1 - η ≤ 1 - θ / 2) (Nat.cast_nonneg d)).trans (p.minimum x hx)

/-- Truncated at zero, even when the cluster has more than d + 1 vertices. -/
theorem Cluster.Part.deficit (p : Cluster.Part G d θ (θ / 2) ρ U K)
    (h : Parameters θ γ ρ) (hd : 1 ≤ γ * d) :
    ((d + 1 - U.card : ℕ) : ℝ) ≤ (d : ℝ) / 10 := by
  by_cases hu : U.card ≤ d + 1
  · rw [Nat.cast_sub hu, Nat.cast_add, Nat.cast_one]
    have hc : (K.card : ℝ) ≤ U.card := by exact_mod_cast card_le_card p.subset
    have hs : γ + 2 * √ρ ≤ 1 / 10 := by linarith only [h.gamma, h.theta, h.small]
    linarith only [p.lower, hc, hd, mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg d)]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hu), Nat.cast_zero]
    positivity

theorem Cluster.Part.budget_for_crossing (p : Cluster.Part G d θ (θ / 2) ρ U K)
    (h : Parameters θ γ ρ) (hr : G.IsRegularOfDegree d) (hd : 1 ≤ γ * d)
    (hq : d + 1 = 2 * q) : CrossBudget G U d q (γ * d) := by
  intro x hx
  have hd' : 0 < γ * d := lt_of_lt_of_le one_pos hd
  have he : (degIn G U x : ℝ) + (G.neighborFinset x \ U).card = d := by
    exact_mod_cast (degIn_add_out G U x).trans (hr x)
  have he' : ((G.neighborFinset x \ U).card : ℝ) ≤ (d : ℝ) / 20 := by
    have hs : θ / 2 ≤ 1 / 20 := by linarith only [h.theta]
    linarith only [he, p.minimum x hx, mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg d)]
  have hcut : (cutSize G U : ℝ) ≤ (d : ℝ) / 20 * (γ * d) := by
    have hs : 4 * √ρ ≤ γ / 20 := by linarith only [h.small, h.positive]
    linarith only [p.cut, mul_le_mul_of_nonneg_right hs (sq_nonneg (d : ℝ))]
  have hq' : (d : ℝ) + 1 = 2 * q := by exact_mod_cast hq
  have hc : 2 * ((d : ℝ) / 20 + d / 10 + d / 20) < (q : ℝ) := by
    linarith only [hq', Nat.cast_nonneg (α := ℝ) d]
  linarith only [hcut, mul_lt_mul_of_pos_right hc hd',
    mul_le_mul_of_nonneg_right (add_le_add he' (p.deficit h hd)) hd'.le]

end LinearArboricity
