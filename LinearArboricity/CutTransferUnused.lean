import LinearArboricity.CutTransferFirst

/-!
The unused free edges satisfy the stage bound (M1). Besides ineligible
edges the only losses are labels missed by the matching.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Cut Cut.Draw Body LinearArboricity.Scale Payment Nibble Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {k : ℕ} {V : Type u} [Fintype V] {I Y : Type u} [Fintype Y]
    {M : SimpleGraph V} {R : I → Fin k → Y → Finset V}
    {T : I → Payment.Task Y k} {i : I} {u v : Y} {c : Fin k} {x : V}
    {d n : ℕ} {q t : ℝ} {a : Fin n → I} {l r : Fin n → Y}

variable {f : V → Bool} {P : Finset (Link V n)}

noncomputable def remainder (T : I → Payment.Task Y k) (P : Finset (Link V n))
    (R : I → Fin k → Y → Finset V) (i : I) := (T i).R \ Waiting.joined (first P R i) univ

noncomputable def skipped (P : Finset (Link V n)) (a : Fin n → I)
    (l r : Fin n → Y) (i : I) (u : Y) :=
  (incident a l r i u).filter fun j ↦ Sum.inl j ∉ P.biUnion vertices

namespace StageMatching

variable (h : StageMatching T M R d q t a l r f P)
include h

lemma edge_used {j : Fin n} (hj : Sum.inl j ∈ P.biUnion vertices) :
    (Waiting.joined (first P R (a j)) univ).Adj (l j) (r j) := by
  obtain ⟨⟨m,e⟩,he,hj⟩ := mem_biUnion.mp hj
  have heq : j = m := label_mem.mp hj
  subst m
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hh : (retain (candidate M R a l r) f j).Adj x y := mem_triples.mp (h.subset he)
    have hl : (links P).Adj x y := (links_mem h.subset _).mpr ⟨j,he⟩
    rcases hh.1.2.2 with ⟨c,hx,hy⟩ | ⟨c,hy,hx⟩
    · exact ⟨c,mem_univ _,h.distinct j,x,hx,y,hy,hl⟩
    · exact ⟨c,mem_univ _,h.distinct j,y,hy,x,hx,hl.symm⟩

lemma skipped_cap (i : I) (u : ↥(verts (T i).J)) :
    ((skipped P a l r i u).card : ℝ) ≤ 4*q/height d := by
  have hh := h.missed ⟨i,.inl u⟩
  let e := (Sum.inl : Fin n → Point V n)
  have he : (skipped P a l r i u).image e ⊆
      activeControls (controls T R a l r) f ⟨i,.inl u⟩ \ P.biUnion vertices := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem e (mem_filter.mp hj).1,
      fun _ h₀ ↦ by cases h₀⟩,(mem_filter.mp hj).2⟩
  rw [← card_image_of_injective (skipped P a l r i u) (Sum.inl_injective (β := V))]
  exact le_trans (Nat.cast_le.mpr (card_le_card he)) (hh.trans_eq (by simp only [sizes]; ring))

lemma skipped_cover (i : I) (u : Y) :
    (remainder T P R i).neighborFinset u ⊆
      ((T i).R.neighborFinset u \ (eligible T M R d i).neighborFinset u) ∪
        (skipped P a l r i u).image (opposite l r u) := by
  intro v hv
  rw [mem_neighborFinset] at hv
  by_cases he : v ∈ (eligible T M R d i).neighborFinset u
  · rw [← h.image] at he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    refine mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,?_⟩,rfl⟩)
    intro hm
    have hu := h.edge_used hm
    obtain ⟨h₁,h₂⟩ := at_end hj
    apply hv.2
    change s(u,opposite l r u j) ∈ (Waiting.joined (first P R i) univ).edgeSet
    rw [← h₁,← h₂]
    exact hu
  · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr hv.1,he⟩)

end StageMatching

namespace StageSize

variable (s : StageSize d k q)
include s

lemma removal_cost : L4 d + 2 * √(L4 d) ≤ q/height d := by
  have hp := s.large.pos
  have hh : √(L4 d) ≤ L4 d := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_self_of_one_le s.large.one (by norm_num)
  have ht := Real.rpow_le_self_of_one_le s.large.one (by norm_num : (1:ℝ)/200 ≤ 1)
  have hc : 3 ≤ L4 d ^ 2 := by nlinarith only [s.large.four]
  rw [le_div_iff₀ s.pos]
  refine le_trans (mul_le_mul (by linarith only [hh] :
    L4 d + 2 * √(L4 d) ≤ 3 * L4 d) ht s.pos.le (by positivity)) ?_
  have he := (pow_le_pow_right₀ s.large.one (by decide : 4 ≤ 10)).trans (s.minimum.trans s.low)
  linarith only [he,mul_le_mul_of_nonneg_right hc (sq_nonneg (L4 d))]

lemma small_ratio : 5 * L2 d ^ 12 ≤ L4 d ^ ((1:ℝ)/600) := by
  have hp := s.large.pos
  have hh : 5 * L2 d ^ 12 ≤ L2 d ^ 13 := by
    rw [show 13=12+1 by rfl,pow_succ' _ 12,mul_le_mul_iff_left₀ (pow_pos s.large.regular.pos _)]
    linarith only [s.large.regular.scale]
  refine hh.trans ?_
  apply le_of_pow_le_pow_left₀ (by decide : 600 ≠ 0) (by positivity)
  rw [← pow_mul,← Real.rpow_mul_natCast hp.le,
    show (1:ℝ)/600 * (600:ℕ) = 1 by norm_num,Real.rpow_one]
  refine le_trans (pow_le_pow_right₀ s.large.regular.one (by decide : 13 * 600 ≤ 5000 * 2)) ?_
  rw [pow_mul]
  exact (pow_le_pow_left₀ (by positivity) s.large.sizes.two_le _).trans
    ((pow_le_pow_right₀ (by linarith only [s.three] : 1 ≤ L3 d)
      (by decide : 2 ≤ 5000)).trans s.large.sizes.three_le)

lemma after_scale :
    L2 d ^ 12 * (5*q/height d) ≤ 2 * L4 d ^ (-(1:ℝ)/300) * q := by
  have hp := s.large.pos
  have ht := s.positive.trans_le s.low
  have he : L4 d ^ ((1:ℝ)/600) / height d = L4 d ^ (-(1:ℝ)/300) := by
    rw [height,← Real.rpow_sub hp]
    norm_num
  have hh := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right s.small_ratio s.pos.le) ht.le
  rw [he] at hh
  have hn := mul_nonneg (Real.rpow_nonneg hp.le (-(1:ℝ)/300)) ht.le
  rw [show L2 d ^ 12 * (5*q/height d) = 5 * L2 d ^ 12 / height d * q by ring]
  linarith only [hh,hn]

end StageSize

lemma StageMatching.local_loss (h : StageMatching T M R d q t a l r f P)
    (b : Post T M R d q t) (s : StageSize d k q) (i : I) (u : Y) (hu : u ∈ verts (T i).J) :
    ((remainder T P R i).degree u : ℝ) ≤ 5*q/height d := by
  haveI : NeZero k := ⟨ne_of_gt (Nat.cast_pos.mp s.positive)⟩
  have hs := h.skipped_cover i u
  rw [← card_neighborFinset_eq_degree]
  refine le_trans (Nat.cast_le.mpr (((card_le_card hs).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_image_le _))) ?_
  rw [Nat.cast_add]
  have hc : ((skipped P a l r i u).card : ℝ) ≤ 4*q/height d := h.skipped_cap i ⟨u,hu⟩
  exact (add_le_add ((b.removed i u).trans s.removal_cost) hc).trans_eq (by ring)

theorem StageMatching.unused [Fintype I] (h : StageMatching T M R d q t a l r f P)
    (b : Post T M R d q t) (s : StageSize d k q)
    (hc : ∀ u, ((univ.filter fun i ↦ u ∈ verts (T i).J).card : ℝ) ≤ L2 d ^ 12) (u : Y) :
    ∑ i, ((remainder T P R i).degree u : ℝ) ≤ 2 * L4 d ^ (-(1:ℝ)/300) * q := by
  let S := univ.filter fun i ↦ u ∈ verts (T i).J
  have he (i : I) (_ : i ∈ univ) (hi : i ∉ S) : ((remainder T P R i).degree u : ℝ) = 0 := by
    have hu : u ∉ verts (T i).J := fun hv ↦ hi (mem_filter.mpr ⟨mem_univ _,hv⟩)
    have hl : remainder T P R i ≤ (T i).J := fun _ _ he ↦ (b.data i).free he.1
    rw [Nat.eq_zero_of_le_zero ((degree_le_of_le hl).trans (degree_out hu).le),Nat.cast_zero]
  rw [← sum_subset (subset_univ S) he]
  refine le_trans (sum_le_sum (fun i hi ↦ h.local_loss b s i u (mem_filter.mp hi).2)) ?_
  rw [sum_const,nsmul_eq_mul]
  have hp := s.pos
  have ht := s.positive.trans_le s.low
  exact (mul_le_mul_of_nonneg_right (hc u) (by positivity)).trans s.after_scale

theorem StageMatching.additional [Fintype I] (h : StageMatching T M R d q t a l r f P)
    (b : Post T M R d q t) (s : StageSize d k q)
    (hc : ∀ u, ((univ.filter fun i ↦ u ∈ verts (T i).J).card : ℝ) ≤ L2 d ^ 12) (u : Y) :
    ∑ i, ∑ c, (((leftOver P (R i c u)).card : ℝ) - mark (R i c) f u) ≤
      16 * L2 d ^ 12 * k / height d := by
  let S := univ.filter fun i ↦ u ∈ verts (T i).J
  have he (i : I) (_ : i ∈ univ) (hi : i ∉ S) :
      ∑ c, (((leftOver P (R i c u)).card : ℝ) - mark (R i c) f u) = 0 := by
    have hu : u ∉ verts (T i).J := fun hv ↦ hi (mem_filter.mpr ⟨mem_univ _,hv⟩)
    have ht (c) : R i c u = ∅ :=
      not_nonempty_iff_eq_empty.mp (mt (b.support_location i c u) hu)
    simp [Cut.Draw.mark,leftOver,ht]
  rw [← sum_subset (subset_univ S) he]
  refine le_trans (sum_le_sum (fun i hi ↦ h.vertex b i ⟨u,(mem_filter.mp hi).2⟩)) ?_
  rw [sum_const,nsmul_eq_mul]
  have hp := s.pos
  have ht := s.positive.trans_le s.low
  refine le_trans (mul_le_mul (hc u) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left s.high (by norm_num : (0:ℝ) ≤ 4)) hp.le)
    (by positivity) (by positivity)) ?_
  exact le_of_eq (by ring)

end LinearArboricity.Cycles.StageRanks
