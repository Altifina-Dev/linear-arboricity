import LinearArboricity.WaitingScale

/-! Blocked neighborhood and tag bounds for the beginning of stage zero.
The branch hypotheses concern the individual rounding steps. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Waiting
open Body Scale Stage

universe u

variable {V : Type u} [Fintype V] {J G B N H : SimpleGraph V} {d r q k K : ℕ}
    {X Y : Finset V} {A : Finset (Finset V)} {a w p D : ℝ} {ks : List ℕ}
    {m : Fin ks.length → V → ℕ} {b : V → ℕ}

lemma initial_neighbors (hd : Pool.Large d) (hg : G.IsRegularOfDegree d)
    (hi : Cover.Initial G A d B N X) (hsub : J ≤ G) (hk : floorDeg d ≤ k) (v : V) :
    (degIn J X v : ℝ) ≤ 1 / log d * k := by
  have hpos := hd.growth.log_degree
  have hp := hd.regular.dpos
  have hh := hi.blocked _ (Cover.given_neighbor G A v)
  rw [card_neighborFinset_eq_degree, hg v, div_self hp.ne'] at hh
  have hu : degIn J X v ≤ degIn G X v := by
    refine card_le_card (inter_subset_inter ?_ (Subset.refl _))
    intro w hw
    exact (mem_neighborFinset _ _ _).mpr (hsub ((mem_neighborFinset _ _ _).mp hw))
  refine le_trans (Nat.cast_le.mpr hu) (hh.trans ?_)
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (zero_lt_one.trans hpos)]
  have he := (log_floor hd).trans hk
  have h2 : (2 : ℝ) ≤ log d ^ 3 := by
    have hh := hd.growth.log_log
    unfold base at hh
    have hm := Real.log_le_sub_one_of_pos (zero_lt_one.trans hpos)
    have ht : log d ≤ log d ^ 3 := by
      simpa using pow_le_pow_right₀ hpos.le (show 1 ≤ 3 by decide)
    norm_num at hh
    linarith only [hm, hh, ht]
  linarith only [he, mul_le_mul_of_nonneg_right h2
    (pow_nonneg (zero_lt_one.trans hpos).le 9)]

lemma root_cost (hd : Pool.Large d) (he : d = 2*q + 1) : floorDeg d ≤ q := by
  have hp := hd.regular.pos
  have hq : 1 ≤ q := by
    have hh : 1 < d := by exact_mod_cast hd.regular.degree
    omega
  have hu : (d : ℝ) ≤ q * 3 := by exact_mod_cast (show d ≤ q * 3 by omega)
  rw [floorDeg, div_le_iff₀ (by positivity)]
  have hh : L2 d ≤ L2 d ^ 12 := by
    simpa using pow_le_pow_right₀ hd.regular.one (show 1 ≤ 12 by decide)
  exact hu.trans (mul_le_mul_of_nonneg_left (le_trans
    (by linarith only [hd.regular.scale]) hh) (Nat.cast_nonneg _))

/-- The kernel denominator may depend on the vertex. -/
theorem first_neighbors (hd : Pool.Large d) (hg : G.IsRegularOfDegree d)
    (hi : Cover.Initial G A d B N X) (hsub : H ≤ G)
    (hw : Budget d w p) (ha : 0 ≤ a)
    (hc : 1 + 24*a*D + D ≤ log d ^ ((1 : ℝ)/4))
    {s t l : ℕ} {v : V} (hk : floorDeg d ≤ k)
    (hs : (s : ℝ) ≤ D*log d) (ht : (t : ℝ) ≤ D*log d^2)
    (hb : Exposure (log d) a k (degIn H X v) s t l (degIn J Y v)) :
    (degIn J Y v : ℝ) ≤ iota w * l / p ∧ (degIn J Y v : ℝ) ≤ iota w * l := by
  have h := hb.total hw.positive_log ha zero_le_one
    (initial_neighbors hd hg hi hsub hk v) hs ht
  have h1 := h.trans (mul_le_mul_of_nonneg_right (hw.bound hc) (Nat.cast_nonneg _))
  exact ⟨by rw [mul_div_right_comm]; exact h1,
    h1.trans (mul_le_mul_of_nonneg_right hw.weak (Nat.cast_nonneg _))⟩

lemma schedule_min (hs : Schedule (Stage.minimum d) q ks r) :
    ∀ i, Stage.minimum d ≤ ks.get i := by
  induction hs with
  | stop => intro i; exact Fin.elim0 i
  | step h _ ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h.minimum
    · exact ih j

variable {I : Type*} {S : Finset I} {F : I → Finset V}

theorem first_tags (hd : Pool.Large d) (ht : Transfer.Large K d)
    (hg : G.IsRegularOfDegree d) (hi : Cover.Initial G A d B N X)
    (hsub : J ≤ G) (hj : Expander J d)
    (hs : Schedule (Stage.minimum d) q ks r) (htg : Tagged J d r ks m b)
    (hw : Budget d w p) (hc : 3 * (1 + 2 * D) ≤ log d ^ ((1 : ℝ)/4))
    (hn : (S.card : ℝ) ≤ D * log d ^ 2)
    (h : ∀ i ∈ S, ∀ v ∈ verts J,
      (degIn J (F i) v : ℝ) ≤ 2 / log d ^ 3 * J.degree v) :
    (∑ v ∈ X ∪ S.biUnion F, (b v : ℝ)) ≤ iota w * r * weight d J ∧
    ∀ i, (∑ v ∈ X ∪ S.biUnion F, (m i v : ℝ)) ≤ iota w * ks.get i * weight d J := by
  have hu := coarse_light hd ht hg hi hsub hj hn h
  have hr : Stage.minimum d ≤ r := by have := hs.remainder.1; omega
  obtain ⟨h1,h2⟩ := htg.blocked hd hj hr (schedule_min hs) hu
  have hw' : 0 ≤ weight d J := sum_nonneg (fun v _ => share_nonneg hd.regular J v)
  have he : 3 * ((1 + 2 * D) / log d) ≤ iota w := by
    rw [← mul_div_assoc]
    exact (hw.bound hc).trans hw.weak
  have hh (n : ℕ) := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)) hw'
  exact ⟨h1.trans (hh r), fun i => (h2 i).trans (hh _)⟩

end LinearArboricity.Waiting
