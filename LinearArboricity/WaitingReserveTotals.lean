import LinearArboricity.WaitingReserveRequest

/-! The direction estimate and the group escape inequality yield
the required score for each activation test. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Fragments Links Scale Body Scores Directions

universe u

variable {V J W : Type u} [Fintype W] [Fintype J] [Fintype V]
    {I : Type*} [Fintype I] {G : SimpleGraph V} {k d K c : ℕ} {task : J → Task V k}
    {limit q t low η : ℝ} {L : W → SimpleGraph V} {tags : J → W → V → Finset I}
    {loc : I → W × V} {i : W} {B : Finset J} {v : V}

def Escape (task : J → Task V k) (tags : J → W → V → Finset I)
    (d c : ℕ) (η : ℝ) (i : W) (B : Finset J) :=
  let w := ∑ j ∈ B, weight d (task j).J
  let m := fun v => ((∑ j ∈ B, (tags j i v).card : ℕ) : ℝ)
  (∑ v, m v) ≤ 201/100*c*w ∧ η*c*w ≤ ∑ v, m v*(1-m v/(2*c))

lemma radius_bound (h : Pool.Large d) (hd : Transfer.Large K d) :
    100 * (window d:ℝ) * log d ≤ blockSize d 1000 := by
  have he : (window d:ℝ) ≤ 2*L2 d^500 := blockSize_high hd _
  have hp := h.regular.pos
  have hu := mul_le_mul (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 100)) h.log hd.pos.le (by positivity)
  refine hu.trans (le_trans ?_ (Nat.le_ceil _))
  rw [mul_assoc,mul_assoc,← pow_succ,show 500+1=501 by rfl]
  linarith only [scale_gap hd (by decide : 501 < 1000),pow_nonneg hp.le 501]

omit [Fintype W] [Fintype I] in
lemma card_bound (h : Subjects task d q t) (hd : Transfer.Large K d)
    (ht : Room tags task c) (hb : qualify G task d limit B) (hl : limit ≤ 2*d) (i : W) :
    (present tags i B).card ≤ d^3 := by
  have he := (Nat.cast_le.mpr (card_le_card (present_sub ht i B))).trans (grounds_size h hb hl)
  have hc : ((present tags i B).card:ℝ) ≤ (d:ℝ)^3 := by
    refine he.trans ?_
    have hu := power_bound hd (by decide : 12 ≤ 1000)
    rw [pow_succ (d:ℝ) 2,sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hd.two hu
      (pow_nonneg h.large.regular.pos.le _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  exact_mod_cast hc

omit [Fintype W] [Fintype I] in
theorem reward_bound (h : Subjects task d q t) (hd : Transfer.Large K d)
    (ht : Room tags task c) (hu : Distinct tags)
    (hb : qualify G task d limit B) (hl : limit ≤ 2*d)
    (hg : Girth (L i) (blockSize d 1000)) (hc : 36 ≤ c)
    (hη : 38 ≤ η*c) (he : Escape task tags d c η i B) :
    η/20*c*(∑ j ∈ B, weight d (task j).J) ≤
      ∑ v ∈ present tags i B, (reward L tags d c B i v : ℝ) := by
  let S := present tags i B
  have hs := card_bound h hd ht hb hl i
  have hs' : 1 ≤ window d := by
    have hh := SparsePaths.window_lower h.large hd
    exact_mod_cast (show (1:ℝ) ≤ window d by linarith only [hh,hd.log])
  have hg' := directions_bound (G := L i) (s := window d) (d := d)
    (fun x p hp => (radius_bound h.large hd).trans_lt (Nat.cast_lt.mpr (hg x p hp)))
    hs hs' hd.growth.log_degree.le
  let m := fun v => (marked tags B i v).card
  let r := fun v => (exitsAlong L tags d B i v).card
  have hr : ∑ v ∈ S, (r v:ℝ) ≤ 4*S.card := by exact_mod_cast hg'
  have hw : 0 ≤ ∑ j ∈ B, weight d (task j).J :=
    sum_nonneg fun j _ => (div_nonneg h.large.regular.dpos.le
      (pow_nonneg h.large.regular.pos.le _)).trans ((h.sites j).expander.lower h.large.regular)
  have hz (v) (hv : v ∉ S) : (m v:ℝ) = 0 := by
    unfold m
    exact_mod_cast Nat.eq_zero_of_not_pos (fun hh => hv (present_iff.mpr hh))
  unfold Escape at he
  dsimp only at he
  refine total_score S m r hc hw hη (fun _ hv => present_iff.mp hv) ?_ hr ?_
  · rw [sum_subset (subset_univ S) (fun v _ hv => hz v hv)]
    simpa only [m,marked_count hu,show (2.01:ℝ)=201/100 by norm_num] using he.1
  · rw [sum_subset (subset_univ S) (fun v _ hv => by rw [hz v hv,zero_mul])]
    simpa only [m,marked_count hu] using he.2

end LinearArboricity.Terminal.Project
