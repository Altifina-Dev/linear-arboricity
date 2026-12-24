import LinearArboricity.PaymentRaw

/-! Claim on excluded vertices. The square of the centered total
on a set expands into a sum of the pair estimates. Its diagonal
and the exceptional pairs together have a separate row bound. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ} {T : Task V k}
  {v u : V} {c c' : Fin k} {q t ε K ι : ℝ} {X Y S : Finset V}

namespace Task

noncomputable def bulk (d k : ℕ) := 16 + L2 d ^ 2 * ((k:ℝ) / L4 d)

lemma center_identity (T : Task V k) (d : ℕ) (u v : V) :
    (∑ c, T.center d c u * T.center d c v) =
      T.joint u v - k * share d T.J u * share d T.J v -
        ((∑ c, (T.tag c u : ℝ)) - 2*k*share d T.J u) * share d T.J v / 2 -
        ((∑ c, (T.tag c v : ℝ)) - 2*k*share d T.J v) * share d T.J u / 2 := by
  have he (c) : T.center d c u * T.center d c v =
      (T.tag c u : ℝ) * T.tag c v / 4 - T.tag c u * share d T.J v / 2 -
      T.tag c v * share d T.J u / 2 + share d T.J u * share d T.J v := by
    unfold center
    ring
  simp_rw [he]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← Body.sum_div, ← Body.sum_div,
    ← Body.sum_div, ← sum_mul, ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold joint
  ring

lemma square_sum (T : Task V k) (d : ℕ) (S : Finset V) :
    ∑ c, (∑ v ∈ S, T.center d c v)^2 =
      ∑ u ∈ S, ∑ v ∈ S, ∑ c, T.center d c u * T.center d c v := by
  have hh (c) : (∑ v ∈ S, T.center d c v)^2 =
      ∑ u ∈ S, ∑ v ∈ S, T.center d c u * T.center d c v := by
    rw [sq, sum_mul]
    exact sum_congr rfl fun u _ => mul_sum _ _ _
  simp_rw [hh]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

namespace Data

variable (h : T.Data d q t ε K ι X) (hd : Pool.Large d)
include h hd

lemma bias (u v : V) :
    |((∑ c, (T.tag c u : ℝ)) - 2*k*share d T.J u) * share d T.J v / 2| ≤ 4 := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
    abs_of_nonneg (share_nonneg hd.regular T.J v), ← Nat.cast_sum]
  have hh := mul_le_mul (h.total.close u) (h.toShape.share_upper hd v)
    (share_nonneg hd.regular _ _) (by norm_num)
  linarith only [hh]

lemma diag (v : V) :
    ∑ c, T.center d c v * T.center d c v ≤ (k:ℝ) := by
  have hh (c) : T.center d c v * T.center d c v ≤ 1 := by
    suffices h0 : -1 ≤ T.center d c v ∧ T.center d c v ≤ 1 by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h0.1) (sub_nonneg.mpr h0.2)]
    unfold center
    have hh : (T.tag c v : ℝ) ≤ 2 := by exact_mod_cast h.small c v
    constructor <;> linarith only [Nat.cast_nonneg (α := ℝ) (T.tag c v), hh,
      h.toShape.share_upper hd v, share_nonneg hd.regular T.J v]
  simpa using sum_le_sum (s := univ) (fun c _ => hh c)

lemma row_sum (u : V) (S : Finset V) :
    ∑ v ∈ S, ∑ c, T.center d c u * T.center d c v ≤
      S.card * bulk d k + k * L2 d ^ 600 + k := by
  obtain ⟨δ, hn, hu, he⟩ := h.product
  have hb : 0 ≤ bulk d k := by unfold bulk; have := hd.pos; positivity
  have hs (v) : ∑ c, T.center d c u * T.center d c v ≤
      bulk d k + δ u v + if v = u then (k:ℝ) else 0 := by
    by_cases hv : v = u
    · subst v
      rw [if_pos rfl]
      exact (h.diag hd u).trans (le_add_of_nonneg_left (add_nonneg hb (hn _ _)))
    rw [if_neg hv, center_identity, bulk]
    linarith only [(abs_le.mp (he u v (Ne.symm hv))).2,
      (abs_le.mp (h.bias hd u v)).1, (abs_le.mp (h.bias hd v u)).1]
  refine (sum_le_sum (s := S) (fun v _ => hs v)).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
  have ha := (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun v _ _ => hn u v)).trans (hu u)
  exact add_le_add (add_le_add le_rfl ha)
    ((sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun v _ _ => by
      split <;> positivity)).trans (by simp))

lemma bulk_bound : 200 * L3 d ^ 3 * L2 d ^ 12 * bulk d k ≤ k := by
  have hp := hd.regular.pos
  have ht := hp.trans_le (three_lower hd)
  have hu := hd.pos
  have he : 16 ≤ L2 d ^ 2 * ((k:ℝ) / L4 d) :=
    hd.regular.scale.trans ((show L2 d ≤ L2 d^2 by simpa using pow_le_pow_right₀ hd.regular.one (by decide : 1 ≤ 2)).trans
      (le_mul_of_one_le_right (sq_nonneg _) ((one_le_div hu).mpr (minimum_four hd h.stages))))
  have hb : bulk d k ≤ 2 * (L2 d ^ 2 * ((k:ℝ) / L4 d)) := by
    unfold bulk
    linarith only [he]
  have hl : 400 * L3 d ^ 3 * L2 d ^ 14 ≤ L4 d := by
    have hh := mul_le_mul_of_nonneg_right
      (show 400 ≤ L2 d ^ 3 by linarith only [constant hd])
      (show 0 ≤ L2 d ^ 14 * L3 d ^ 3 by positivity)
    linarith only [hh, small_power hd (a := 17) (b := 3) (by decide)]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 200 * L3 d ^ 3 * L2 d ^ 12)).trans ?_
  calc
    _ = (400 * L3 d ^ 3 * L2 d ^ 14) * ((k:ℝ) / L4 d) := by ring
    _ ≤ L4 d * ((k:ℝ) / L4 d) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by field_simp

lemma drift_bound :
    200 * L3 d ^ 3 * (k * L2 d ^ 600 + (k:ℝ)) ≤ k * weight d T.J := by
  have hp := hd.regular.pos
  have ht := hp.trans_le (three_lower hd)
  have he : 400 * L3 d ^ 3 * L2 d ^ 600 ≤ weight d T.J := by
    refine le_trans ?_ (h.expander.lower hd.regular)
    rw [le_div_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_right
      (show 400 ≤ L2 d ^ 3 by linarith only [constant hd])
      (show 0 ≤ L2 d ^ 624 * L3 d ^ 3 by positivity)
    linarith only [hh, (small_power hd (a := 627) (b := 3) (by decide)).trans (four_le hd)]
  have hh := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) k)
  have hm := mul_le_mul_of_nonneg_left (one_le_pow₀ hd.regular.one (n := 600))
    (show 0 ≤ (k:ℝ) * L3 d ^ 3 by positivity)
  linarith only [hh, hm]

lemma variance (hs : S ⊆ verts T.J) :
    (∑ c, (∑ v ∈ S, T.center d c v)^2) ≤
      S.card * (d * weight d T.J / (100 * L3 d ^ 3)) := by
  have ht := hd.regular.pos.trans_le (three_lower hd)
  have hp := h.toShape.weight_pos hd
  have hb : 0 ≤ bulk d k := by unfold bulk; have := hd.pos; positivity
  have hh := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)).trans (h.toShape.weight_lower hd)
  have hu := mul_le_mul_of_nonneg_right hh (show 0 ≤ 200 * L3 d ^ 3 * bulk d k by positivity)
  have h1 := mul_le_mul_of_nonneg_left (h.bulk_bound hd) hp.le
  have h2 := h.drift_bound hd
  have h3 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.size) hp.le
  rw [square_sum]
  refine (sum_le_sum (s := S) fun u _ => h.row_sum hd u S).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  linarith only [hu, h1, h2, h3]

end Data

end Task

end LinearArboricity.Payment
