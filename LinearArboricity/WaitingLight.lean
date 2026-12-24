import LinearArboricity.WaitingNeighbors

/-! Initial and accumulated blocked neighborhoods in a bipartite expander. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Waiting
open Body Scale Stage

universe u

variable {V : Type u} [Fintype V] {J G B N : SimpleGraph V} {d r k K : ℕ}
    {X Y : Finset V} {A : Finset (Finset V)} {a b : ℝ}

lemma degIn_union (G : SimpleGraph V) (X Y : Finset V) (v : V) :
    (degIn G (X ∪ Y) v : ℝ) ≤ degIn G X v + degIn G Y v := by
  unfold degIn
  rw [inter_union_distrib_left]
  exact_mod_cast card_union_le _ _

lemma Light.union (h : Light J X a) (h' : Light J Y b) : Light J (X ∪ Y) (a + b) := by
  intro v
  rw [add_mul]
  exact (degIn_union _ _ _ _).trans (add_le_add (h v) (h' v))

lemma log_floor (hd : Pool.Large d) : log d ^ 12 ≤ floorDeg d := by
  have ht : L2 d ^ 24 ≤ L2 d ^ 5000 :=
    pow_le_pow_right₀ hd.regular.one (by decide)
  have he : L4 d ≤ (d : ℝ) :=
    (by simpa using pow_le_pow_right₀ hd.one (show 1 ≤ 33 by decide) :
      L4 d ≤ L4 d ^ 33).trans hd.growth.four_le
  have hl := hd.growth.log_degree
  rw [floorDeg, le_div_iff₀ (pow_pos hd.regular.pos _)]
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (zero_le_one.trans hl.le) hd.log 12) (pow_nonneg hd.regular.pos.le 12)) ?_
  rw [← pow_add]
  exact ht.trans (hd.separate.trans he)

lemma initially_light (hd : Pool.Large d) (hg : G.IsRegularOfDegree d)
    (hi : Cover.Initial G A d B N X) (hsub : J ≤ G) (hj : Expander J d) :
    Light J X (1 / log d) := by
  have hpos := hd.growth.log_degree
  have hp := hd.regular.dpos
  intro v
  by_cases hv : v ∈ verts J
  · have hh := hi.blocked _ (Cover.given_neighbor G A v)
    rw [card_neighborFinset_eq_degree, hg v, div_self hp.ne'] at hh
    have hu : degIn J X v ≤ degIn G X v := by
      refine card_le_card (inter_subset_inter ?_ (Subset.refl _))
      intro w hw
      exact (mem_neighborFinset _ _ _).mpr (hsub ((mem_neighborFinset _ _ _).mp hw))
    refine le_trans (Nat.cast_le.mpr hu) (hh.trans ?_)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (zero_lt_one.trans hpos)]
    have he := (log_floor hd).trans (hj.degree v hv)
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
  · have he := degree_out hv
    have hn : degIn J X v ≤ J.degree v := card_le_card inter_subset_left
    rw [he, Nat.cast_zero, mul_zero]
    exact_mod_cast (hn.trans he.le)

variable {I : Type*} {S : Finset I} {F : I → Finset V} {C : ℝ}

lemma rounds_light (hd : Transfer.Large K d)
    (hn : (S.card : ℝ) ≤ C * log d ^ 2)
    (h : ∀ i ∈ S, ∀ v ∈ verts J,
      (degIn J (F i) v : ℝ) ≤ 2 / log d ^ 3 * J.degree v) :
    Light J (S.biUnion F) (2 * C / log d) := by
  intro v
  by_cases hv : v ∈ verts J
  · let w := Protect.indicator (J.neighborFinset v)
    have hw : ∀ x, 0 ≤ w x := by intro x; unfold w Protect.indicator; split <;> norm_num
    have ht (i) (hi : i ∈ S) : ∑ x ∈ F i, w x ≤ 2 / log d ^ 3 * J.degree v := by
      rw [Protect.indicator_sum]
      exact h i hi v hv
    exact (Protect.indicator_sum _ _).symm.le.trans (Transfer.total_loss hd hw
      (Nat.cast_nonneg _) hn ht)
  · have he := degree_out hv
    have hn : degIn J (S.biUnion F) v ≤ J.degree v := card_le_card inter_subset_left
    rw [he, Nat.cast_zero, mul_zero]
    exact_mod_cast (hn.trans he.le)

theorem coarse_light (hd : Pool.Large d) (ht : Transfer.Large K d)
    (hg : G.IsRegularOfDegree d) (hi : Cover.Initial G A d B N X)
    (hsub : J ≤ G) (hj : Expander J d)
    (hn : (S.card : ℝ) ≤ C * log d ^ 2)
    (h : ∀ i ∈ S, ∀ v ∈ verts J,
      (degIn J (F i) v : ℝ) ≤ 2 / log d ^ 3 * J.degree v) :
    Light J (X ∪ S.biUnion F) ((1 + 2 * C) / log d) := by
  rw [add_div]
  exact (initially_light hd hg hi hsub hj).union (rounds_light ht hn h)

end LinearArboricity.Waiting
