import LinearArboricity.PaymentVariance

/-! Vertices where the total load would be too high can be excluded
from every payment of the expander at once. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ} {T : Task V k}
  {v u : V} {c c' : Fin k} {q t ε K ι : ℝ} {X Y S : Finset V}

namespace Task

noncomputable def excluded (T : Task V k) (d : ℕ) :=
  (verts T.J).filter fun v => T.Small d ∧
    weight d T.J / L3 d < ∑ c, T.cost c * T.center d c v

namespace Data

variable (h : T.Data d q t ε K ι X) (hd : Pool.Large d)
include h hd

lemma cost_sq (hs : T.Small d) (he : K * ε ≤ 1) :
    ∑ c, (T.cost c : ℝ)^2 ≤ L3 d * weight d T.J / d * weight d T.J := by
  have hw := h.toShape.weight_pos hd
  have hp := hd.regular.pos.trans_le (three_lower hd)
  refine (sum_le_sum (s := univ) (fun c _ => (sq (T.cost c : ℝ)).le.trans
    (mul_le_mul_of_nonneg_right (h.singles hs c) (Nat.cast_nonneg _)))).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((h.sum_small hs).trans
    (by linarith only [mul_le_mul_of_nonneg_right he hw.le])) (by positivity)

lemma excluded_size (he : K * ε ≤ 1) :
    ((T.excluded d).card : ℝ) ≤ weight d T.J / 100 := by
  let S := T.excluded d
  let w := weight d T.J
  let z := L3 d
  have hw : 0 < w := h.toShape.weight_pos hd
  have hz : 0 < z := hd.regular.pos.trans_le (three_lower hd)
  have hp : (0:ℝ) < d := zero_lt_one.trans hd.regular.degree
  rcases S.eq_empty_or_nonempty with h0 | hS
  · change (S.card : ℝ) ≤ w / 100
    rw [h0, card_empty, Nat.cast_zero]
    positivity
  have hsmall : T.Small d := (mem_filter.mp hS.choose_spec).2.1
  have hs : S ⊆ verts T.J := filter_subset _ _
  have hx : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hS)
  let a (c : Fin k) := ∑ v ∈ S, T.center d c v
  have ha : S.card * (w/z) ≤ ∑ c, T.cost c * a c := by
    unfold a
    simp_rw [mul_sum]
    rw [sum_comm]
    have hh := sum_le_sum (s := S) (fun v hv => (mem_filter.mp
      (show v ∈ T.excluded d from hv)).2.2.le)
    rwa [sum_const, nsmul_eq_mul] at hh
  have hh : (S.card * (w/z))^2 ≤
      (z*w/d*w) * (S.card * (d*w / (100*z^3))) :=
    (pow_le_pow_left₀ (by positivity) ha 2).trans
      ((sum_mul_sq_le_sq_mul_sq univ (fun c => (T.cost c : ℝ)) a).trans
        (mul_le_mul (h.cost_sq hd hsmall he) (h.variance hd hs)
          (sum_nonneg fun c _ => sq_nonneg _) (by positivity)))
  have ht : (S.card : ℝ) ≤ w / 100 := by
    apply le_of_mul_le_mul_left _ (show 0 < S.card * (w/z)^2 by positivity)
    calc
      _ = (S.card * (w/z))^2 := by ring
      _ ≤ _ := hh
      _ = _ := by field_simp
  exact ht

lemma price (hK : 0 ≤ K) (hε : 0 ≤ ε) (v : V) (hv : v ∈ verts T.J)
    (hs : v ∉ T.excluded d) :
    ∑ c, T.cost c * (T.tag c v : ℝ) ≤
      2 * (K * ε * share d T.J v + 1 / L3 d) * weight d T.J := by
  have hp := h.toShape.share_pos hd hv
  have hw := h.toShape.weight_pos hd
  have hz := hd.regular.pos.trans_le (three_lower hd)
  by_cases hh : T.Small d
  · have hh' : ∑ c, T.cost c * T.center d c v ≤ weight d T.J / L3 d :=
      not_lt.mp (fun he => hs (mem_filter.mpr ⟨hv, hh, he⟩))
    unfold center at hh'
    simp_rw [mul_sub, ← mul_div_assoc] at hh'
    rw [sum_sub_distrib, ← Body.sum_div, ← sum_mul] at hh'
    rw [div_eq_mul_inv (weight d T.J) (L3 d)] at hh'
    rw [one_div]
    linarith only [hh', mul_le_mul_of_nonneg_right (h.sum_small hh) hp.le]
  have hu : ∑ c, T.cost c * (T.tag c v : ℝ) ≤ 2 * ∑ c, (T.cost c : ℝ) := by
    rw [mul_sum]
    exact sum_le_sum fun c _ => by
      rw [mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h.small c v) |>.trans_eq (by norm_num))
        (Nat.cast_nonneg _)
  have hn : (verts T.J).card / L4 d ^ 3 ≤ weight d T.J / L3 d := by
    rw [div_le_div_iff₀ (pow_pos hd.pos _) hz]
    have hb := (small_power hd (a := 12) (b := 1) (by decide)).trans
      (show L4 d ≤ L4 d^3 by simpa using pow_le_pow_right₀ hd.one (by decide : 1 ≤ 3))
    rw [pow_one] at hb
    exact (mul_le_mul_of_nonneg_right (h.toShape.weight_lower hd) hz.le).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hb hw.le)
  have hx := (h.sum_large hh).trans hn
  rw [div_eq_mul_inv (weight d T.J) (L3 d)] at hx
  rw [one_div]
  linarith only [hu, hx, show 0 ≤ K * ε * share d T.J v * weight d T.J
    by positivity]

lemma color_price (c : Fin k) :
    12 * T.cost c / weight d T.J ≤ 1 / L4 d ^ 2 := by
  have hw := h.toShape.weight_pos hd
  have hz := hd.regular.pos.trans_le (three_lower hd)
  have ht := hd.pos
  have hp := zero_lt_one.trans hd.regular.degree
  rw [div_le_div_iff₀ hw (pow_pos ht _), one_mul]
  by_cases hh : T.Small d
  · have hs : 12 * L3 d * L4 d ^ 2 ≤ d := by
      have hh' : 12 ≤ L4 d := by linarith only [small_constant hd]
      have h3 : L3 d ≤ L4 d := by simpa using power_three hd (by decide : 1 ≤ 5000)
      have hu := mul_le_mul_of_nonneg_right (mul_le_mul hh' h3 hz.le ht.le) (sq_nonneg (L4 d))
      linarith only [hu, power_four hd (by decide : 4 ≤ 5000)]
    apply le_of_mul_le_mul_right _ hp
    linarith only [mul_le_mul_of_nonneg_right hs hw.le,
      mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp (h.singles hh c)) (sq_nonneg (L4 d))]
  have hs : 12 * L2 d ^ 12 ≤ L4 d := by
    have hu := mul_le_mul_of_nonneg_right (show 12 ≤ L2 d by linarith only [hd.regular.scale])
      (pow_nonneg hd.regular.pos.le 12)
    linarith only [hu, (pow_le_pow_right₀ hd.regular.one
      (by decide : 13 ≤ 5000)).trans hd.separate]
  have hc : (T.cost c : ℝ) ≤ (verts T.J).card / L4 d ^ 3 :=
    (single_le_sum (s := univ) (fun u _ => Nat.cast_nonneg (α := ℝ) (T.cost u))
      (mem_univ c)).trans (h.sum_large hh)
  apply le_of_mul_le_mul_right _ ht
  linarith only [(le_div_iff₀ (pow_pos ht _)).mp hc, h.toShape.weight_lower hd,
    mul_le_mul_of_nonneg_left hs hw.le]

end Data

end Task

end LinearArboricity.Payment

/-! Marginal estimates for one balancing pair, then their sum over
all balancing pairs of an expander. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ} {T : Task V k}
  {v u : V} {c c' : Fin k} {q t ε K ι : ℝ} {X Y S : Finset V}

def endpoint (v : V) (e : V × V) := e.1 = v ∨ e.2 = v

lemma prob_mono {A J : Type*} [Fintype A] {f : J → A → ℝ} {a b : J → A → Prop} {j : J}
    (hw : ∀ x, 0 ≤ f j x) (h : ∀ x, 0 < f j x → a j x → b j x) :
    prob f a j ≤ prob f b j := by
  refine sum_le_sum fun x _ => ?_
  rcases (hw x).eq_or_lt with he | hp
  · simp [← he]
  by_cases ha : a j x
  · simp [ha, h x hp ha]
  · simp only [if_neg ha]
    split <;> first | exact hp.le | exact le_rfl

omit [Fintype V] in
lemma prob_union {A J : Type*} [Fintype A] {f : J → A → ℝ} {a : J → A → Prop}
    (b : V → J → A → Prop) {j : J} (hw : ∀ x, 0 ≤ f j x)
    (h : ∀ x, 0 < f j x → a j x → ∃ v ∈ Y, b v j x) :
    prob f a j ≤ ∑ v ∈ Y, prob f (b v) j := by
  unfold prob
  rw [sum_comm (s := Y)]
  refine sum_le_sum fun x _ => ?_
  have hn (v : V) (_ : v ∈ Y) : 0 ≤ if b v j x then f j x else 0 := by
    split <;> first | exact hw _ | exact le_rfl
  rcases (hw x).eq_or_lt with he | hp
  · simp [← he]
  split
  next ha =>
    obtain ⟨v, hv, hh⟩ := h x hp ha
    exact (show f j x ≤ if b v j x then f j x else 0 by rw [if_pos hh]).trans (single_le_sum hn hv)
  · exact sum_nonneg hn

namespace Plan

variable (p : Plan T)

noncomputable def draw (d : ℕ) (X : Finset V) (i : Fin p.count) :=
  T.law d (X ∪ T.excluded d) (p.first i) (p.second i)

def lost (c : Fin k) (v : V) (i : Fin p.count) (e : V × V) :=
  (p.first i = c ∧ e.1 = v) ∨ (p.second i = c ∧ e.2 = v)

omit [Fintype V] in
lemma lost_endpoint {i : Fin p.count} {e : V × V} (h : p.lost c v i e) : endpoint v e :=
  h.imp And.right And.right

variable (h : T.Data d q t ε K ι X) (hd : Pool.Large d)
    (hb : ι ≤ 1 / 1000) (he : K * ε ≤ 1)
include h hd hb he

lemma law (i : Fin p.count) :
    T.Law d (X ∪ T.excluded d) (p.first i) (p.second i) (p.draw d X i) :=
  h.law_valid hd hb (h.excluded_size hd he) _ _

lemma endpoints (i : Fin p.count) (v : V) :
    prob (p.draw d X) (fun _ e => endpoint v e) i ≤
      6 * (T.tag (p.first i) v + (T.tag (p.second i) v : ℝ)) / weight d T.J := by
  have hl := p.law h hd hb he i
  let f := p.draw d X i
  have hh (e : V × V) : (if endpoint v e then f e else 0) ≤
      (if e.1 = v then f e else 0) + (if e.2 = v then f e else 0) := by
    have hu : 0 ≤ f e := hl.nonneg e
    by_cases h₁ : e.1 = v <;> by_cases h₂ : e.2 = v <;> simp [endpoint, h₁,h₂,hu]
  refine (sum_le_sum (s := univ) (fun e _ => hh e)).trans ?_
  rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type,
    sum_comm (f := fun u w => if u = v then f (u,w) else 0)]
  simp only [sum_ite_eq', mem_univ, if_true]
  rw [mul_add, add_div]
  exact add_le_add (hl.row v) (hl.column v)

lemma cancelled (i : Fin p.count) (v : V) (c : Fin k) :
    prob (p.draw d X) (p.lost c v) i ≤
      (if p.first i = c then 12 / weight d T.J else 0) +
      (if p.second i = c then 12 / weight d T.J else 0) := by
  have hl := p.law h hd hb he i
  let f := p.draw d X i
  have hh (e : V × V) : (if p.lost c v i e then f e else 0) ≤
      (if p.first i = c then (if e.1 = v then f e else 0) else 0) +
      (if p.second i = c then (if e.2 = v then f e else 0) else 0) := by
    have hu : 0 ≤ f e := hl.nonneg e
    by_cases h₁ : e.1 = v <;> by_cases h₂ : e.2 = v <;>
      by_cases h₃ : p.first i = c <;> by_cases h₄ : p.second i = c <;>
      simp [lost, h₁,h₂,h₃,h₄,hu]
  refine (sum_le_sum (s := univ) (fun e _ => hh e)).trans ?_
  rw [sum_add_distrib]
  have hw := h.toShape.weight_pos hd
  refine add_le_add ?_ ?_
  · by_cases hi : p.first i = c
    · simp only [hi, if_true, Fintype.sum_prod_type]
      rw [sum_comm]
      simp only [sum_ite_eq', mem_univ, if_true]
      exact (hl.row v).trans (div_le_div_of_nonneg_right
        (by linarith only [show (T.tag (p.first i) v : ℝ) ≤ 2 by exact_mod_cast h.small _ _]) hw.le)
    · simp [hi]
  · by_cases hi : p.second i = c
    · simp only [hi, if_true, Fintype.sum_prod_type, sum_ite_eq', mem_univ]
      exact (hl.column v).trans (div_le_div_of_nonneg_right
        (by linarith only [show (T.tag (p.second i) v : ℝ) ≤ 2 by exact_mod_cast h.small _ _]) hw.le)
    · simp [hi]


end Plan
end LinearArboricity.Payment
