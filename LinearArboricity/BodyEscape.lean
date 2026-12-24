import LinearArboricity.BodySmall

/-! Escape inequality of §8.2. If the total variance of the degree shares
were small, almost all edges would lie in one forbidden dense set. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Body
universe u

variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {d : ℕ}
    {A : Finset (SimpleGraph V)} {θ ε ρ : ℝ}

noncomputable def eps (ρ θ : ℝ) := min (ρ / 2) θ / 20
noncomputable def eta (ρ θ : ℝ) := eps ρ θ ^ 2

lemma eps_pos (hρ : 0 < ρ) (ht : 0 < θ) : 0 < eps ρ θ := by
  unfold eps
  positivity

lemma eta_pos (hρ : 0 < ρ) (ht : 0 < θ) : 0 < eta ρ θ := pow_pos (eps_pos hρ ht) _

lemma tiny (he : 0 < ε) (ht : θ ≤ 1) (ht' : 4 * ε ≤ θ)
    {t n : ℝ} (h : (1 - ε) * n ≤ t) (h' : t ≤ (1 + θ / 2) * d) :
    n ≤ (1 + θ) * d := by
  apply (mul_le_mul_iff_right₀ (show 0 < 1 - ε by linarith)).mp
  have hh : 1 + θ / 2 ≤ (1 - ε) * (1 + θ) := by
    linarith only [ht', mul_le_mul_of_nonneg_left ht he.le]
  rw [← mul_assoc]
  exact h.trans (h'.trans (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg d)))

lemma dense (he : 0 < ε) (he' : 4 * ε ≤ 1) (hr : 4 * ε ≤ ρ / 2)
    (hd : (1 : ℝ) ≤ ε * d) (hd' : 1 < (d : ℝ)) {t n r : ℝ} (hn : 0 ≤ n)
    (h : (1 - ε) * n ≤ t) (ho : r < ε * t) :
    (1 - ρ / 2) * d * n < ((d : ℝ) - 1) * (t - 2 * r) := by
  have ha : (1 - ε) * d ≤ (d : ℝ) - 1 := by linarith
  have hb : (1 - 2 * ε) * (1 - ε) * n < t - 2 * r := by
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 1 - 2 * ε by linarith), ho]
  have hc : 1 - ρ / 2 ≤ (1 - ε) * ((1 - 2 * ε) * (1 - ε)) := by
    linarith only [hr, mul_nonneg (sq_nonneg ε) (show 0 ≤ 5 - 2 * ε by linarith)]
  have he1 : 0 ≤ 1 - ε := by linarith
  have he2 : 0 ≤ 1 - 2 * ε := by linarith
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hb (sub_pos.mpr hd'))
  have hh := mul_le_mul_of_nonneg_right hc (mul_nonneg (Nat.cast_nonneg d) hn)
  have hk := mul_le_mul_of_nonneg_right ha (mul_nonneg (mul_nonneg he2 he1) hn)
  linarith only [hh, hk]

theorem Family.escape (f : Family G d A) (h : Ready d) (hg : Bounded G d) (hG : G ≤ H)
    (hs : Small d θ A) (hρ : 0 < ρ) (ht : 0 < θ) (ht' : θ ≤ 1)
    (hd : 1 ≤ eps ρ θ * d)
    (hdensity : ∀ Y : Finset V, (Y.card : ℝ) ≤ (1 + θ) * d → Cluster.Sparse H d (ρ / 2) Y) :
    eta ρ θ * total d A ≤ ∑ v, mass d A v * (1 - mass d A v) := by
  have he := eps_pos hρ ht
  have he1 : 4 * eps ρ θ ≤ θ := by unfold eps; linarith only [min_le_right (ρ / 2) θ, ht]
  have he2 : 4 * eps ρ θ ≤ ρ / 2 := by unfold eps; linarith only [min_le_left (ρ / 2) θ, hρ]
  by_contra! hbad
  rw [eta, ← mass_total] at hbad
  obtain ⟨Y, hy, ho⟩ := concentration _ (f.mass_bound h hg) he hbad
  rw [mass_total] at hy ho
  have htY := tiny he ht' he1 hy hs
  have hi := dense he (he1.trans ht') he2 hd h.degree (Nat.cast_nonneg Y.card) hy ho
  exact hi.not_ge ((f.inside h hG Y).trans ((Cluster.sparse_iff _ _ _ _).mp (hdensity Y htY)))

lemma eventually_escape (hρ : 0 < ρ) (ht : 0 < θ) :
    ∃ D : ℕ, ∀ d ≥ D, 1 ≤ eps ρ θ * d := by
  obtain ⟨D, hD⟩ := exists_nat_gt (1 / eps ρ θ)
  refine ⟨D, fun d hd => ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ (eps_pos hρ ht)).mp (hD.le.trans (by exact_mod_cast hd))

end LinearArboricity.Body
