import LinearArboricity.CoverRound
import LinearArboricity.CoverInitial

/-! The estimates after all merger rounds, and the initial receiver of v44
§8.1 from a proper edge coloring. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cover

universe u

variable {V : Type u} [Fintype V] {d : ℕ} {G M : SimpleGraph V}
  {A : Finset (Finset V)} {F : Fin (d+1) → SimpleGraph V}

lemma Large.factor_bound (hd : Large d) :
    factor d ^ Nat.log 2 d ≤ 4 / (d : ℝ) := by
  let k := Nat.log 2 d
  have hd' := hd.degree
  have hx : (2 : ℝ)^k ≤ d := by
    exact_mod_cast Nat.pow_log_le_self 2 (show d ≠ 0 by omega)
  have hy : (d : ℝ) < 2 ^ (k + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
  have h2 : (1 : ℝ) / 2 ≤ log 2 := by
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have he := Real.log_le_log (by positivity) hx
  rw [Real.log_pow] at he
  have hk : (k : ℝ) ≤ 2 * log d := by
    linarith only [he, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)]
  have hs : (k : ℝ) * slack d ≤ log 2 := by
    have hl := hd.log_bound
    unfold slack
    rw [← mul_div_assoc, mul_one]
    exact le_trans ((div_le_iff₀ (by linarith)).mpr (by linarith only [hk, hl])) h2
  have hpow : (1 + slack d)^k ≤ 2 := by
    have hm : 1 + slack d ≤ exp (slack d) := by
      rw [add_comm]; exact Real.add_one_le_exp _
    refine le_trans (pow_le_pow_left₀ (by linarith [hd.slack_le.1]) hm k) ?_
    rw [← Real.exp_nat_mul, ← Real.le_log_iff_exp_le (by norm_num)]
    exact hs
  change factor d ^ k ≤ _
  rw [factor, div_pow, div_le_div_iff₀ (by positivity) hd.pos]
  rw [pow_succ] at hy
  linarith only [mul_le_mul_of_nonneg_right hpow hd.pos.le, hy]

/-- Every vertex is absent from at most one class of a proper (d+1)-coloring. -/
lemma pack_of_proper (hreg : G.IsRegularOfDegree d) (hp : Partitions G F)
    (hm : ∀ i x, (F i).degree x ≤ 1) : Pack G F := by
  refine ⟨hp.2.1, hm, fun x i j hi hj => ?_⟩
  let U := univ.filter fun k => x ∈ (F k).support
  have hx : d ≤ U.card := by
    refine le_trans (hreg x).ge ?_
    rw [hp.degree_eq_sum]
    have he : ∑ k, (F k).degree x = ∑ k ∈ U, (F k).degree x := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro k _ h
      exact Nat.eq_zero_of_not_pos fun hn => h (mem_filter.mpr ⟨mem_univ _,
        ((F k).degree_pos_iff_mem_support _).mp hn⟩)
    rw [he]
    simpa using sum_le_sum (s := U) (fun k _ => hm k x)
  have hc : Uᶜ.card ≤ 1 := by
    rw [card_compl, Fintype.card_fin]
    omega
  exact card_le_one.mp hc _ (mem_compl.mpr (fun h => hi (mem_filter.mp h).2))
    _ (mem_compl.mpr (fun h => hj (mem_filter.mp h).2))



lemma near_matching (h : Pack G F) (hd : Large d) (hreg : G.IsRegularOfDegree d)
    (ha : ExteriorFamily A d) : ∃ M, Near G M A d := by
  let k := Nat.log 2 d
  have hd' := hd.degree
  let e : Fin (2 ^ k) ↪ Fin (d+1) :=
    Fin.castLEEmb ((Nat.pow_log_le_self 2 (show d ≠ 0 by omega)).trans (Nat.le_succ d))
  obtain ⟨M, hsub, hm, hb⟩ := iterate (h.reindex e) hd (given_tested hreg (by omega) ha)
  refine ⟨M, hsub, hm, ?_⟩
  intro S hs
  have hc : ((S ∩ defects (F ∘ e)).card : ℝ) ≤ S.card := by
    exact_mod_cast card_le_card inter_subset_left
  have hf : 0 ≤ factor d := by unfold factor; linarith [hd.slack_le.1]
  have hfac := mul_le_mul hd.factor_bound hc (by positivity) (by positivity)
  rw [show 4 / (d : ℝ) * S.card = 4 * (S.card / (d : ℝ)) by ring] at hfac
  have he : 6 * error d ≤ (log d) ^ 4 := by
    unfold error
    linarith only [hd.power.1, sq_nonneg (log d)]
  have he' : 0 ≤ error d := by unfold error; positivity
  have h4 : 4 ≤ (log d) ^ 4 := by
    have h2 : (1 : ℝ) ≤ (log d) ^ 2 := by nlinarith [hd.log_bound]
    linarith only [h2, hd.power.1]
  linarith only [hfac, hb S hs, he,
    mul_le_mul_of_nonneg_right h4 (show 0 ≤ S.card / (d : ℝ) by positivity),
    mul_nonneg he' (pow_nonneg hf (Nat.log 2 d))]

theorem initial_of_proper (hd : Large d) (hreg : G.IsRegularOfDegree d)
    (ha : ExteriorFamily A d) (hp : Partitions G F) (hm : ∀ i x, (F i).degree x ≤ 1) :
    ∃ B N X, Initial G A d B N X := by
  obtain ⟨M, hM⟩ := near_matching (pack_of_proper hreg hp hm) hd hreg ha
  exact initial_of_near hd hreg ha hM

lemma eventually_ready : ∃ D : ℕ, ∀ d ≥ D, Large d ∧
    20 * (log d)^8 ≤ (d : ℝ) ^ (0.04 : ℝ) := by
  obtain ⟨A, hA⟩ := eventually_large
  obtain ⟨B, hB⟩ := Sampling.large_eventually (by norm_num : (0 : ℝ) < 1)
  refine ⟨max A B, fun d hd => ?_⟩
  obtain ⟨ha, hb⟩ := max_le_iff.mp hd
  have hl := (hA d ha).log_bound
  refine ⟨hA d ha, le_trans ?_ (hB d hb).tests⟩
  refine le_trans ?_ (pow_le_pow_right₀ (show 1 ≤ log d by linarith) (show 9 ≤ 201 by decide))
  rw [show (log d) ^ 9 = log d * log d ^ 8 by ring]
  exact mul_le_mul_of_nonneg_right (show 20 ≤ log d by linarith) (show 0 ≤ (log d)^8 by positivity)

end LinearArboricity.Cover
