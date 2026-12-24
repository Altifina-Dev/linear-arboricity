import LinearArboricity.PaymentExcluded

/-! Charges at a fixed vertex for one expander. The estimates
depend on the vertex share and on the number of cancelled tags in
a specified color. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ} {T : Task V k}
  {v u : V} {c c' : Fin k} {q t ε K ι : ℝ} {X Y S : Finset V}

namespace Plan

variable (p : Plan T) (h : T.Data d q t ε K ι X) (hd : Pool.Large d)
    (hb : ι ≤ 1 / 1000) (he : K * ε ≤ 1)
include h hd hb he

lemma color_total (c : Fin k) (v : V) :
    ∑ i, prob (p.draw d X) (p.lost c v) i ≤ 1 / L4 d ^ 2 := by
  refine le_trans (sum_le_sum (s := univ) (fun i _ => p.cancelled h hd hb he i v c)) ?_
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, p.first_count, p.second_count, ← add_mul, ← Nat.cast_add]
  rw [← mul_div_assoc, mul_comm]
  exact h.color_price hd c

lemma allowed {i : Fin p.count} {e : V × V} (hp : 0 < p.draw d X i e) (hv : endpoint v e) :
    v ∈ verts T.J ∧ v ∉ T.excluded d := by
  have hh := (p.law h hd hb he i).support e hp
  rcases hv with rfl | rfl
  · exact ⟨h.toShape.left_sub hh.left, fun hu => hh.fresh.1 (mem_union_right _ hu)⟩
  · exact ⟨h.toShape.right_sub hh.right, fun hu => hh.fresh.2 (mem_union_right _ hu)⟩

lemma zero {i : Fin p.count} (hn : ¬(v ∈ verts T.J ∧ v ∉ T.excluded d)) :
    prob (p.draw d X) (fun _ e => endpoint v e) i = 0 := by
  refine sum_eq_zero fun e _ => ?_
  split
  next hv =>
    have hh := (p.law h hd hb he i).nonneg e
    exact le_antisymm (not_lt.mp fun hp => hn (p.allowed h hd hb he hp hv)) hh
  · rfl

lemma point_total (hK : 0 ≤ K) (hε : 0 ≤ ε) (v : V) :
    ∑ i, prob (p.draw d X) (fun _ e => endpoint v e) i ≤
      if v ∈ verts T.J then 12 * (K * ε * share d T.J v + 1 / L3 d) else 0 := by
  by_cases hv : v ∈ verts T.J
  · rw [if_pos hv]
    have hw := h.toShape.weight_pos hd
    by_cases hs : v ∈ T.excluded d
    · have hp := h.toShape.share_pos hd hv
      have hz := hd.regular.pos.trans_le (three_lower hd)
      rw [sum_eq_zero (fun i _ => p.zero h hd hb he (fun hh => hh.2 hs))]
      positivity
    refine le_trans (sum_le_sum (s := univ) (fun i _ => p.endpoints h hd hb he i v)) ?_
    rw [← Body.sum_div, ← mul_sum, p.prices (fun c => (T.tag c v : ℝ)), div_le_iff₀ hw]
    linarith only [h.price hd hK hε v hv hs]
  rw [if_neg hv]
  exact le_of_eq (sum_eq_zero fun i _ => p.zero h hd hb he (fun hh => hv hh.1))

end Plan

end LinearArboricity.Payment

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ} {q t ε K ι : ℝ} {M G H : SimpleGraph V} {X Y S : Finset V}
    {T : I → Task V k} {r : ℕ} {v u : V} {j : I} {c : Fin k}

structure Inputs (T : I → Task V k) (d : ℕ) (q t ε K ι : ℝ) (X : Finset V) : Prop where
  large : Pool.Large d
  data : ∀ i, (T i).Data d q t ε K ι X
  overlap : ∀ v, ((univ.filter fun i => v ∈ verts (T i).J).card : ℝ) ≤ L2 d ^ 12
  weight : ∀ v, ∑ i, share d (T i).J v ≤ 1
  cost : 1 ≤ K
  eps : 1 / log d ^ 3 ≤ ε
  small : K * ε ≤ 1 / 100000
  block : ι ≤ 1 / 1000

namespace Inputs

variable (h : Inputs T d q t ε K ι X)
include h

lemma positive : 0 < ε := lt_of_lt_of_le (one_div_pos.mpr
  (pow_pos (zero_lt_one.trans h.large.growth.log_degree) 3)) h.eps

lemma cost_pos : 0 < K := zero_lt_one.trans_le h.cost

lemma at_most_one : K * ε ≤ 1 := h.small.trans (by norm_num)

lemma drift : (L2 d ^ 12) * (1 / L3 d) ≤ K * ε := by
  have hh := h.large
  have hp := zero_lt_one.trans hh.growth.log_degree
  have hz := hh.regular.pos.trans_le (three_lower hh)
  refine le_trans ?_ (le_mul_of_one_le_left h.positive.le h.cost)
  refine le_trans ?_ h.eps
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hz (by positivity), one_mul]
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hh.log 3)
    (pow_nonneg hh.regular.pos.le 12)
  rw [← pow_add] at hu
  exact hu.trans (power_two hh (by decide))

lemma point (v : V) :
    (∑ i, if v ∈ verts (T i).J then
      12 * (K * ε * share d (T i).J v + 1 / L3 d) else 0) ≤ 24 * (K * ε) := by
  let S := univ.filter (fun i => v ∈ verts (T i).J)
  have hs : ∑ i ∈ S, share d (T i).J v ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
      share_nonneg h.large.regular _ _)).trans (h.weight v)
  have hz := h.large.regular.pos.trans_le (three_lower h.large)
  have hh : S.card * (1 / L3 d) ≤ K * ε :=
    (mul_le_mul_of_nonneg_right (h.overlap v) (by positivity)).trans h.drift
  rw [← sum_filter, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  change 12 * (K * ε * (∑ i ∈ S, share d (T i).J v) + S.card * (1 / L3 d)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg h.cost_pos.le h.positive.le), hh]

end Inputs

namespace Job

variable (p : ∀ i, Plan (T i))

noncomputable def draw (d : ℕ) (X : Finset V) (w : Job p) :=
  (p w.1).draw d X w.2

def lost (j : I) (c : Fin k) (v : V) (w : Job p) (e : V × V) :=
  w.1 = j ∧ (p w.1).lost c v w.2 e

variable (h : Inputs T d q t ε K ι X)
include h

lemma law (w : Job p) : (T w.1).Law d (X ∪ (T w.1).excluded d)
    ((p w.1).first w.2) ((p w.1).second w.2) (draw p d X w) :=
  (p w.1).law (h.data _) h.large h.block h.at_most_one _

lemma endpoints (v : V) :
    ∑ w, prob (draw p d X) (fun _ e => endpoint v e) w ≤ 24 * (K * ε) := by
  rw [Fintype.sum_sigma]
  exact (sum_le_sum (s := univ) (fun i _ =>
    (p i).point_total (h.data i) h.large h.block h.at_most_one h.cost_pos.le h.positive.le v)).trans
    (h.point v)

lemma color (j : I) (c : Fin k) (v : V) :
    ∑ w, prob (draw p d X) (lost p j c v) w ≤ 1 / L4 d ^ 2 := by
  rw [Fintype.sum_sigma, sum_eq_single j]
  · have hh (i : Fin (p j).count) :
        prob (draw p d X) (lost p j c v) ⟨j,i⟩ =
        prob ((p j).draw d X) ((p j).lost c v) i := by
      simp only [prob, draw, lost, true_and]
    simp_rw [hh]
    exact (p j).color_total (h.data j) h.large h.block h.at_most_one c v
  · intro i _ hn
    simp [prob, lost, hn]
  · simp

end Job

end LinearArboricity.Payment
