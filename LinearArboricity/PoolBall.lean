import LinearArboricity.BodyPrepared

/-! Local certificates for the last-stage pool. A violation of degeneracy
must give a dense subset in one of the tested balls. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Pool

open Body Scale

universe u

variable {V : Type u} [Fintype V] {G Q : SimpleGraph V} {d r M : ℕ}
    {X U : Finset V} {x y : V}

lemma in_next (hy : y ∈ ball G x r) {z : V} (he : G.Adj y z) :
    z ∈ ball G x (r+1) := by
  obtain ⟨p, hp⟩ := (mem_filter.mp hy).2
  exact mem_filter.mpr ⟨mem_univ _, p.concat he, by simpa using hp⟩

lemma ball_mono {s : ℕ} (hrs : r ≤ s) : ball G x r ⊆ ball G x s := by
  intro v hv
  obtain ⟨p, hp⟩ := (mem_filter.mp hv).2
  exact mem_filter.mpr ⟨mem_univ _, p, hp.trans hrs⟩

lemma ball_symm (hy : y ∈ ball G x r) : x ∈ ball G y r := by
  obtain ⟨p, hp⟩ := (mem_filter.mp hy).2
  exact mem_filter.mpr ⟨mem_univ _, p.reverse, by simpa using hp⟩

lemma growth (hsub : Q ≤ G) (hx : x ∈ U) (hM : 0 < M)
    (hu : ∀ v ∈ U, 2 * M < degIn Q U v)
    (h : ∀ X ⊆ ball G x r, X ⊆ U → inc Q X ≤ M * X.card) :
    2 ^ r ≤ (U ∩ ball G x r).card := by
  induction r with
  | zero =>
    rw [pow_zero]
    exact card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ _, .nil, by simp⟩⟩⟩
  | succ r ih =>
    let S := U ∩ ball G x r
    let T := U ∩ ball G x (r+1)
    have hst : S ⊆ T := inter_subset_inter (Subset.refl _) (ball_mono (Nat.le_succ _))
    have hh := ih fun Y hb hy => h Y (hb.trans (ball_mono (Nat.le_succ _))) hy
    have hc : ∀ v ∈ S, 2 * M ≤ degIn Q T v := by
      intro v hv
      refine (hu v (mem_inter.mp hv).1).le.trans (card_le_card ?_)
      intro w hw
      obtain ⟨e, hw'⟩ := mem_inter.mp hw
      exact mem_inter.mpr ⟨e, mem_inter.mpr ⟨hw', in_next (mem_inter.mp hv).2
        (hsub ((mem_neighborFinset _ _ _).mp e))⟩⟩
    have hs : ∑ _v ∈ S, 2 * M ≤ M * T.card :=
      (sum_le_sum hc).trans ((sum_le_sum_of_subset hst).trans
        (h T inter_subset_right inter_subset_left))
    rw [sum_const, smul_eq_mul] at hs
    have he : S.card * 2 ≤ T.card := by
      apply Nat.le_of_mul_le_mul_left _ hM
      rw [mul_comm M, mul_assoc]
      exact hs
    rw [pow_succ]
    exact le_trans (Nat.mul_le_mul_right _ hh) he

lemma degenerate (hsub : Q ≤ G) (hM : 0 < M) (hc : U.card < 2 ^ r) (hne : U.Nonempty)
    (h : ∀ x, ∀ X ⊆ ball G x r, X ⊆ U → inc Q X ≤ M * X.card) :
    ∃ v ∈ U, degIn Q U v ≤ 2 * M := by
  by_contra! hh
  obtain ⟨x, hx⟩ := hne
  exact hc.not_ge ((growth hsub hx hM hh (h x)).trans (card_le_card inter_subset_left))

lemma radius_big (hg : Growth 33 d) : d ≤ 2 ^ radius d := by
  have h := hg.log_degree
  have hx : 2 ≤ log d := by
    have hl := hg.log_log
    unfold base at hl
    linarith only [hl, Real.log_le_sub_one_of_pos (show 0 < log d by linarith),
      show (0 : ℝ) ≤ (33 : ℕ) by norm_num]
  have hr : 2 * log d ≤ radius d := by
    refine le_trans ?_ (Nat.le_ceil _)
    have hh := pow_le_pow_right₀ h.le (show 2 ≤ 32 by decide)
    nlinarith
  have ht : (1 : ℝ) / 2 ≤ log 2 := by
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have he : (d : ℝ) ≤ 2 ^ radius d := by
    rw [← Real.log_le_log_iff (show 0 < (d : ℝ) by linarith [hg.degree]) (by positivity),
      Real.log_pow]
    linarith only [hr, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (radius d))]
  exact_mod_cast he

end LinearArboricity.Pool
