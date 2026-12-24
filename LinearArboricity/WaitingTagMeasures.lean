import LinearArboricity.WaitingLight

/-! Protecting tag mass. One can pad the reference measure to twice the
expander weight. This controls the total on both sides at once. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Waiting
open Body Scale Stage

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ}
    {J : SimpleGraph V} {b : V → ℕ} {Y X : Finset V}

noncomputable def tags (k : ℕ) (b : V → ℕ) (Y : Finset V) (x : V) : ℝ :=
  if x ∈ Y then b x / (2 * (k : ℝ)) else 0

omit [Fintype V] in
lemma tags_sum (k : ℕ) (b : V → ℕ) (Y X : Finset V) :
    ∑ v ∈ X, tags k b Y v = (∑ v ∈ X ∩ Y, (b v : ℝ)) / (2 * k) := by
  have he : X.filter (fun v => v ∈ Y) = X ∩ Y := by ext; simp
  unfold tags
  rw [← sum_filter, he, Body.sum_div]

lemma weight_large (hd : Pool.Large d) (hj : Expander J d) :
    log d ^ 12 ≤ weight d J := by
  refine le_trans ?_ (hj.lower hd.regular)
  rw [le_div_iff₀ (pow_pos hd.regular.pos _)]
  have he : L4 d ≤ (d : ℝ) :=
    (by simpa using pow_le_pow_right₀ hd.one (show 1 ≤ 33 by decide) :
      L4 d ≤ L4 d ^ 33).trans hd.growth.four_le
  have hp := zero_le_one.trans hd.growth.log_degree.le
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hd.log 12)
    (pow_nonneg hd.regular.pos.le 24)) ?_
  rw [← pow_add]
  exact (pow_le_pow_right₀ hd.regular.one
    (show 12+24 ≤ 5000 by decide)).trans (hd.separate.trans he)

lemma Balanced.tag_bound (t : Balanced J d k b) (hd : Pool.Large d)
    (hj : Expander J d) (hk : Stage.minimum d ≤ k) (hb : ∀ v, b v ≤ J.degree v)
    (Y : Finset V) : ∑ v, tags k b Y v ≤ 2 * weight d J := by
  have hp : (0 : ℝ) < k := by exact_mod_cast ((minimum_power d).pos.trans_le hk)
  rw [tags_sum, univ_inter, div_le_iff₀ (by positivity)]
  have hu := sum_le_sum (s := Y) fun v _ => t.upper hd hj hk hb v
  rw [← mul_sum] at hu
  have hs : ∑ v ∈ Y, share d J v ≤ weight d J :=
    sum_le_sum_of_subset_of_nonneg (subset_univ Y) (fun v _ _ => share_nonneg hd.regular J v)
  have hw : 0 ≤ weight d J := sum_nonneg fun v _ => share_nonneg hd.regular J v
  linarith only [hu, mul_le_mul_of_nonneg_left hs hp.le, mul_nonneg hp.le hw]

lemma tag_measures (hd : Pool.Large d) (F : I → SimpleGraph V)
    (m : I → V → ℕ) (c : I → ℕ) (S : I → Finset V)
    (he : ∀ i, Expander (F i) d)
    (hm : ∀ i v, m i v ≤ 2 * c i)
    (hu : ∀ i, ∑ v, tags (c i) (m i) (S i) v ≤ 2 * weight d (F i))
    {K : ℕ} (ht : ∀ v, ∑ i, m i v ≤ d ^ K) :
    Protect.Measures (fun i => tags (c i) (m i) (S i))
      (fun i => 2 * weight d (F i)) K d := by
  refine ⟨?_, hu, ?_, ?_⟩
  · intro i v
    unfold tags
    split
    · by_cases hc : c i = 0
      · simp [hc]
      · have hp : (0 : ℝ) < c i := by exact_mod_cast Nat.pos_of_ne_zero hc
        refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
        rw [one_mul]
        exact_mod_cast hm i v
    · norm_num
  · intro i
    have hh := weight_large hd (he i)
    linarith only [hh, pow_nonneg (zero_le_one.trans hd.growth.log_degree.le) 12]
  · intro v
    let T := univ.filter (fun i => 0 < tags (c i) (m i) (S i) v)
    have hh : ∑ _i ∈ T, (1 : ℕ) ≤ ∑ i ∈ T, m i v := by
      refine sum_le_sum ?_
      intro i hi
      have hp := (mem_filter.mp hi).2
      by_contra! h
      have hz : m i v = 0 := by omega
      simp [tags, hz] at hp
    have hu' : ∑ i ∈ T, m i v ≤ ∑ i, m i v :=
      sum_le_sum_of_subset_of_nonneg (subset_univ T) fun _ _ _ => Nat.zero_le _
    simpa [T] using hh.trans (hu'.trans (ht v))

end LinearArboricity.Waiting
