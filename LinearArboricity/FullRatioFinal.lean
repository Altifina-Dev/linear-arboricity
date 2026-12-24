import LinearArboricity.FullRatioExtract

/-! The intermediate lower bound on each cut of the specific
quotient maximizer, followed by all the mass and pool estimates. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Body.Ratio

universe u

variable {V : Type u} [Fintype V] {G H J D : SimpleGraph V} {W U X Y : Finset V}
    {d : ℕ}

lemma half_drop {L : ℝ} (hl : 1 ≤ L) :
    exp (-(log 2 / L)) ≤ 1 - 1/(3*L) := by
  have hp := zero_lt_one.trans_le hl
  have hh : 1/2 ≤ log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at this
    linarith
  have he := (add_le_add_right (div_le_div_of_nonneg_right hh hp.le) 1).trans
    (Real.add_one_le_exp (log 2/L))
  rw [Real.exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he
    (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith only [hl]))))
  field_simp
  nlinarith only [hl]

lemma Step.average_degree (h : Step G H D W U d) (hd : Ready d) {x : V} (hx : x ∈ U) :
    ((inc D U:ℝ) / 2) / U.card ≤ (inside D U).degree x := by
  have hh := (h.ratio.restrict hd h.size h.lower).degree hx
  unfold avg at hh
  rw [inside_degree D hx,div_right_comm]
  linarith only [hh]

theorem Step.cut (h : Step G H D W U d) (hd : Ready d)
    (hxy : Disjoint X Y) (he : X ∪ Y = U) (hc : X.card ≤ Y.card) :
    ((inc D U:ℝ)/2) * (X.card / (U.card:ℝ)) / (3*log (n0 d)) ≤
      cutSize (inside D U) X := by
  by_cases hn : X.Nonempty
  · have hX : X ⊆ U := he ▸ subset_union_left
    have hY : Y ⊆ U := he ▸ subset_union_right
    have hu : (U.card:ℝ) = X.card + (Y.card:ℝ) := by
      rw [← he,card_union_of_disjoint hxy,Nat.cast_add]
    have hs : (X.card:ℝ) ≤ Y.card := Nat.cast_le.mpr hc
    have hv : (0:ℝ) < X.card := Nat.cast_pos.mpr (card_pos.mpr hn)
    have hl := Real.log_le_log (show 0 < 2 * (X.card:ℝ) by positivity)
      (show 2*(X.card:ℝ) ≤ U.card by linarith only [hu,hs])
    rw [Real.log_mul (by norm_num) hv.ne'] at hl
    have hw := log_size hd
    have hr : (log X.card - log U.card) / log (n0 d) ≤ -(log 2 / log (n0 d)) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith only [hl]) (zero_le_one.trans hw)
    have hp : 0 ≤ avg D U := by unfold avg; positivity
    have ht := (h.ratio.comparison (hX.trans h.ratio.sub) hn).trans
      (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hr).trans (half_drop hw)) hp)
    have hx := mul_le_mul_of_nonneg_right ht hv.le
    rw [show avg D X * X.card = (inc D X:ℝ) from div_mul_cancel₀ _ hv.ne'] at hx
    have hi : (inc D U:ℝ) = inc D X + (inc D Y:ℝ) + 2 * (between D X Y:ℝ) := by
      rw [← he]
      exact_mod_cast inc_union D hxy
    have b := h.ratio.restrict hd h.size h.lower
    rw [inside_cut D hxy he,show (inc D U:ℝ)/2 * (X.card / (U.card:ℝ)) =
        avg D U * X.card / 2 by unfold avg; ring]
    have ha := b.bound hY
    have hb := congrArg (fun t : ℝ => avg D U * t) hu
    simp only [div_eq_mul_inv] at hx ⊢
    linarith only [hx,ha,hb,b.eq,hi]
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem bodies {B N : SimpleGraph V} {A : Finset (Finset V)} {θ ρ : ℝ}
    (hd : Threshold ρ θ d) (hp : 0 < ρ) (ht : 0 < θ) (ht' : θ ≤ 1)
    (hreg : G.IsRegularOfDegree d) (hi : Cover.Initial G A d B N X)
    (hs : ∀ Y : Finset V, (Y.card : ℝ) ≤ (1 + θ) * d → Cluster.Sparse G d (ρ / 2) Y)
    (R : SimpleGraph V) :
    ∃ P H, Extracts d ((G \ R) \ (B ⊔ N)) P H ∧ Prepared (G \ R) B N H P d ρ θ ∧
      Bounds G H P d ρ θ ∧
      ∀ {q r : ℕ} {ks : List ℕ}, Pool.Large d → Stage.Schedule (Stage.minimum d) q ks r →
        d = 2*q+1 → ks ≠ [] → ∀ W : Finset V,
        ∃ (last : Fin ks.length) (Q : Fin ks.length → SimpleGraph V → SimpleGraph V),
          last.val + 1 = ks.length ∧ Pool.Pools P d W (Pool.time (Scale.tau d) r ks) last Q := by
  obtain ⟨P,H,h,b⟩ := prepare_deleted hd hp ht ht' hreg hi hs R
  exact ⟨P,H,h,b,b.bounds hreg,fun {_ _ _} => b.pools⟩

end LinearArboricity.Body.Ratio
