import LinearArboricity.PaymentScale

/-! Initial edge weights and marginals in §10.2. The random input
is an ordered pair, always directed from the first side to the second. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ} {T : Task V k}
  {v u : V} {c c' : Fin k} {q t ε K ι : ℝ} {X Y S : Finset V}

namespace Task

noncomputable def amount (T : Task V k) (d : ℕ) (c : Fin k) (v : V) :=
  (T.tag c v : ℝ) / share d T.J v

noncomputable def raw (T : Task V k) (d : ℕ) (c c' : Fin k) (u v : V) :=
  if u ∈ T.A ∧ T.Q.Adj u v then T.amount d c u * T.amount d c' v else 0

lemma amount_nonneg (T : Task V k) (hd : Pool.Large d) (c : Fin k) (v : V) :
    0 ≤ T.amount d c v := div_nonneg (Nat.cast_nonneg _) (share_nonneg hd.regular _ _)

lemma raw_nonneg (T : Task V k) (hd : Pool.Large d) (c c' : Fin k) (u v : V) :
    0 ≤ T.raw d c c' u v := by
  unfold raw
  split
  · exact mul_nonneg (T.amount_nonneg hd _ _) (T.amount_nonneg hd _ _)
  · exact le_rfl

namespace Data

variable (h : T.Data d q t ε K ι X) (hd : Pool.Large d)
include h hd

lemma neighbors (hv : v ∈ verts T.J) (c : Fin k) :
    t * share d T.J v ≤ ∑ u ∈ T.Q.neighborFinset v, T.amount d c u ∧
    ∑ u ∈ T.Q.neighborFinset v, T.amount d c u ≤ 3 * t * share d T.J v := by
  have he (u) (hu : u ∈ T.Q.neighborFinset v) :
      2 * (1 / share d T.J u * T.center d c u) = T.amount d c u - 2 := by
    have hh := h.toShape.share_pos hd (u := u) (mem_verts.mpr
      ⟨v, (h.pool ((mem_neighborFinset _ _ _).mp hu)).symm⟩)
    unfold center amount
    field_simp
  have hsum : 2 * (∑ u ∈ T.Q.neighborFinset v, 1 / share d T.J u * T.center d c u) =
      (∑ u ∈ T.Q.neighborFinset v, T.amount d c u) - (T.Q.degree v : ℝ) * 2 := by
    rw [mul_sum, sum_congr rfl he, sum_sub_distrib, sum_const, nsmul_eq_mul,
      card_neighborFinset_eq_degree]
  have hs := abs_le.mp (h.scalar c _ t (Or.inr ⟨v,hv,Or.inl ⟨rfl,rfl⟩⟩) _ (Or.inr rfl))
  have hdg := h.degree v hv
  have hp := h.toShape.share_pos hd hv
  have hq : 1 ≤ L2 d ^ 12 * share d T.J v := by
    rw [mul_comm]
    exact (div_le_iff₀ (pow_pos hd.regular.pos _)).mp (h.expander.share_le hd.regular hv)
  have hc : L4 d ^ (-(3:ℝ)/4) ≤ 1 / 100 * share d T.J v := by
    refine le_trans (le_mul_of_one_le_right (Real.rpow_nonneg hd.pos.le _) hq) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (small_scalar hd) hp.le
  have hb : (1:ℝ) / L4 d ≤ 1 / 100 * share d T.J v := by
    refine le_trans (le_mul_of_one_le_right (one_div_nonneg.mpr hd.pos.le) hq) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (small_pool hd) hp.le
  constructor <;> linarith only [hs.1, hs.2, hdg.1, hdg.2, hsum,
    mul_le_mul_of_nonneg_left hc h.positive.le, mul_le_mul_of_nonneg_left hb h.positive.le,
    mul_pos hp h.positive]

lemma multiply (hv : v ∈ verts T.J) (c c' : Fin k) :
    t * T.tag c v ≤ T.amount d c v * ∑ u ∈ T.Q.neighborFinset v, T.amount d c' u ∧
    T.amount d c v * (∑ u ∈ T.Q.neighborFinset v, T.amount d c' u) ≤ 3 * t * T.tag c v := by
  have he := h.neighbors hd hv c'
  have hu := T.amount_nonneg hd c v
  have hh : T.amount d c v * share d T.J v = T.tag c v :=
    div_mul_cancel₀ _ (h.toShape.share_pos hd hv).ne'
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left he.1 hu)
    rw [mul_left_comm (T.amount d c v), hh]
  · refine (mul_le_mul_of_nonneg_left he.2 hu).trans ?_
    rw [mul_left_comm (T.amount d c v), hh]

lemma row (hu : u ∈ T.A) (c c' : Fin k) :
    t * T.tag c u ≤ ∑ v, T.raw d c c' u v ∧
    ∑ v, T.raw d c c' u v ≤ 3 * t * T.tag c u := by
  have hh : ∑ v, T.raw d c c' u v =
      T.amount d c u * ∑ v ∈ T.Q.neighborFinset u, T.amount d c' v := by
    have hh : T.Q.neighborFinset u = univ.filter (T.Q.Adj u) := by ext; simp
    rw [mul_sum, hh, sum_filter]
    simp [raw, hu]
  rw [hh]
  exact h.multiply hd (h.toShape.left_sub hu) c c'

lemma row_bound (u : V) (c c' : Fin k) : ∑ v, T.raw d c c' u v ≤ 3 * t * T.tag c u := by
  by_cases hu : u ∈ T.A
  · exact (h.row hd hu c c').2
  simp [raw, hu]
  have := h.positive
  positivity

lemma column_bound (v : V) (c c' : Fin k) : ∑ u, T.raw d c c' u v ≤ 3 * t * T.tag c' v := by
  by_cases hv : v ∈ T.B
  · have hh : ∑ u, T.raw d c c' u v =
        T.amount d c' v * ∑ u ∈ T.Q.neighborFinset v, T.amount d c u := by
      have hh : T.Q.neighborFinset v = univ.filter (T.Q.Adj v) := by ext; simp
      rw [mul_sum, hh, sum_filter]
      refine sum_congr rfl fun u _ => ?_
      by_cases he : T.Q.Adj u v
      · simp [raw, h.toShape.to_left hv he, he, he.symm, mul_comm]
      · simp [raw, he, show ¬T.Q.Adj v u from fun h => he h.symm]
    rw [hh]
    exact (h.multiply hd (h.toShape.right_sub hv) c' c).2
  have hh : ∑ u, T.raw d c c' u v = 0 := by
    refine sum_eq_zero fun u _ => if_neg (fun he => hv (h.toShape.to_right he.1 he.2))
  rw [hh]
  have := h.positive
  positivity

lemma raw_total (c c' : Fin k) :
    9 / 10 * t * weight d T.J ≤ ∑ u, ∑ v, T.raw d c c' u v := by
  have hs := h.scalar c T.A _ (.inl ⟨.inl rfl,rfl⟩) _ (.inl rfl)
  simp only [one_mul, center, sum_sub_distrib, ← Body.sum_div] at hs
  have hl := h.toShape.weight_lower hd
  have hp := h.toShape.weight_pos hd
  have hw : L4 d ^ (-(3:ℝ)/4) * (verts T.J).card ≤ weight d T.J * (1 / 100) := by
    refine (mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hd.pos.le _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (small_scalar hd) hp.le
  have hu : 9/10 * weight d T.J ≤ ∑ u ∈ T.A, (T.tag c u : ℝ) := by
    linarith only [(abs_le.mp hs).1, hw, h.toShape.weight_half, hp]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ T.A)
    (fun u _ _ => sum_nonneg fun v _ => T.raw_nonneg hd _ _ _ _))
  refine le_trans ?_ (sum_le_sum fun u hu => (h.row hd hu c c').1)
  rw [← mul_sum, mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hu h.positive.le

end Data
end Task

end LinearArboricity.Payment

/-! Discard the edges touching blocked or excluded vertices and
renormalize. The resulting probabilities have controlled marginals
on both sides, uniformly in the chosen pair of colors. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ} {T : Task V k}
  {v u : V} {c c' : Fin k} {q t ε K ι : ℝ} {X Y S : Finset V}

namespace Task

noncomputable def clipped (T : Task V k) (d : ℕ) (Y : Finset V) (c c' : Fin k)
    (e : V × V) := if e.1 ∉ Y ∧ e.2 ∉ Y then T.raw d c c' e.1 e.2 else 0

noncomputable def law (T : Task V k) (d : ℕ) (Y : Finset V) (c c' : Fin k)
    (e : V × V) := T.clipped d Y c c' e / ∑ f, T.clipped d Y c c' f

lemma clipped_bounds (T : Task V k) (hd : Pool.Large d) (Y : Finset V)
    (c c' : Fin k) (e : V × V) :
    0 ≤ T.clipped d Y c c' e ∧ T.clipped d Y c c' e ≤ T.raw d c c' e.1 e.2 := by
  unfold clipped
  split
  · exact ⟨T.raw_nonneg hd _ _ _ _, le_rfl⟩
  · exact ⟨le_rfl,T.raw_nonneg hd _ _ _ _⟩

lemma clipped_total (T : Task V k) (hd : Pool.Large d) (Y : Finset V) (c c' : Fin k) :
    (∑ u, ∑ v, T.raw d c c' u v) ≤ (∑ e, T.clipped d Y c c' e) +
      (∑ u ∈ Y, ∑ v, T.raw d c c' u v) + ∑ v ∈ Y, ∑ u, T.raw d c c' u v := by
  have he (f : V → V → ℝ) :
      ∑ u ∈ Y, ∑ v, f u v = ∑ u, ∑ v, if u ∈ Y then f u v else 0 := by
    have hh : Y = univ.filter (· ∈ Y) := by ext; simp
    conv_lhs => rw [hh, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ Y <;> simp [hu]
  rw [Fintype.sum_prod_type, he (T.raw d c c'), he (fun v u => T.raw d c c' u v)]
  rw [sum_comm (f := fun v u => if v ∈ Y then T.raw d c c' u v else 0),
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  by_cases hu : u ∈ Y <;> by_cases hv : v ∈ Y <;>
    simp [clipped, hu, hv, T.raw_nonneg hd c c' u v]

structure Valid (T : Task V k) (X : Finset V) (c c' : Fin k) (e : V × V) : Prop where
  left : e.1 ∈ T.A
  right : e.2 ∈ T.B
  edge : T.Q.Adj e.1 e.2
  fresh : e.1 ∉ X ∧ e.2 ∉ X
  tags : 0 < T.tag c e.1 ∧ 0 < T.tag c' e.2

structure Law (T : Task V k) (d : ℕ) (Y : Finset V) (c c' : Fin k)
    (p : V × V → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ p e
  total : ∑ e, p e = 1
  support : ∀ e, 0 < p e → T.Valid Y c c' e
  row : ∀ u, ∑ v, p (u,v) ≤ 6 * T.tag c u / weight d T.J
  column : ∀ v, ∑ u, p (u,v) ≤ 6 * T.tag c' v / weight d T.J

namespace Data

variable (h : T.Data d q t ε K ι X) (hd : Pool.Large d)
    (hb : ι ≤ 1 / 1000) (hs : (S.card : ℝ) ≤ weight d T.J / 100)
include h hd hb hs

lemma removed (c : Fin k) :
    ∑ u ∈ X ∪ S, 3 * t * T.tag c u ≤ t * weight d T.J / 5 := by
  have hh : ∑ u ∈ S, (T.tag c u : ℝ) ≤ (S.card : ℝ) * 2 := by
    simpa [nsmul_eq_mul] using sum_le_sum (s := S)
      (fun u _ => (show (T.tag c u : ℝ) ≤ 2 by exact_mod_cast h.small c u))
  have hp := h.toShape.weight_pos hd
  have hu : ∑ u ∈ X ∪ S, (T.tag c u : ℝ) ≤ weight d T.J / 15 := by
    have hI : (∑ u ∈ X ∪ S, (T.tag c u : ℝ)) + (∑ u ∈ X ∩ S, (T.tag c u : ℝ)) =
        (∑ u ∈ X, (T.tag c u : ℝ)) + ∑ u ∈ S, (T.tag c u : ℝ) := sum_union_inter
    refine le_trans (le_add_of_nonneg_right
      (sum_nonneg (s := X ∩ S) (fun u _ => Nat.cast_nonneg (α := ℝ) (T.tag c u)))) ?_
    rw [hI]
    linarith only [h.blocked c, hh, hs, mul_le_mul_of_nonneg_right hb hp.le, hp]
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hu h.positive.le]

lemma remaining (c c' : Fin k) :
    t * weight d T.J / 2 ≤ ∑ e, T.clipped d (X ∪ S) c c' e := by
  have hh := (h.raw_total hd c c').trans (T.clipped_total hd (X ∪ S) c c')
  have hl := (sum_le_sum (s := X ∪ S) (fun u _ => h.row_bound hd u c c')).trans
    (h.removed hd hb hs c)
  have hr := (sum_le_sum (s := X ∪ S) (fun v _ => h.column_bound hd v c c')).trans
    (h.removed hd hb hs c')
  linarith only [hh, hl, hr]

theorem law_valid (c c' : Fin k) : T.Law d (X ∪ S) c c' (T.law d (X ∪ S) c c') := by
  let Y := X ∪ S
  let f := T.clipped d Y c c'
  let a := ∑ e, f e
  have hw := h.toShape.weight_pos hd
  have ht := h.positive
  have ha : 0 < a := lt_of_lt_of_le (by positivity) (h.remaining hd hb hs c c')
  have low (e) : 0 ≤ f e := (T.clipped_bounds hd _ _ _ e).1
  have up (e) : f e ≤ T.raw d c c' e.1 e.2 := (T.clipped_bounds hd _ _ _ e).2
  have divide (m : ℕ) {y : ℝ} (hy : y ≤ 3 * t * m) :
      y / a ≤ 6 * m / weight d T.J := by
    rw [div_le_div_iff₀ ha hw]
    have hn : t * weight d T.J / 2 ≤ a := h.remaining hd hb hs c c'
    linarith only [mul_le_mul_of_nonneg_right hy hw.le,
      mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) m)]
  refine ⟨fun e => div_nonneg (low e) ha.le, ?_, ?_, ?_, ?_⟩
  · unfold law
    rw [← Body.sum_div, div_self ha.ne']
  · intro e he
    have hh : 0 < f e := (div_pos_iff_of_pos_right ha).mp he
    change 0 < T.clipped d Y c c' e at hh
    unfold clipped raw at hh
    split at hh
    next hf =>
      split at hh
      next he' =>
        refine ⟨he'.1, h.toShape.to_right he'.1 he'.2, he'.2, hf, ?_, ?_⟩
        · by_contra! hn
          simp [amount, Nat.eq_zero_of_le_zero hn] at hh
        · by_contra! hn
          simp [amount, Nat.eq_zero_of_le_zero hn] at hh
      · exact (lt_irrefl _ hh).elim
    · exact (lt_irrefl _ hh).elim
  · intro u
    unfold law
    rw [← Body.sum_div]
    exact divide _ ((sum_le_sum (fun v _ => up (u,v))).trans (h.row_bound hd u c c'))
  · intro v
    unfold law
    rw [← Body.sum_div]
    exact divide _ ((sum_le_sum (fun u _ => up (u,v))).trans (h.column_bound hd v c c'))

end Data
end Task

end LinearArboricity.Payment
