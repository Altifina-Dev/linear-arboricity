import LinearArboricity.CutTransferRange

/-! The lower weighted-degree bound accounts for the neighbors
deleted by either exclusion. Count each omitted neighbor once. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Body LinearArboricity.Scale Payment Nibble Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {k : ℕ} {V : Type u} [Fintype V] {I Y : Type*} [Fintype Y]
    {M : SimpleGraph V} {R : I → Fin k → Y → Finset V}
    {T : I → Payment.Task Y k} {i : I} {u v : Y} {c : Fin k} {x : V}
    {d n : ℕ} {q t : ℝ} {a : Fin n → I} {l r : Fin n → Y}
    {Q : I → SimpleGraph Y}

structure LabelFilter (T : I → Payment.Task Y k) (M : SimpleGraph V)
    (R : I → Fin k → Y → Finset V) (d : ℕ) (Q : I → SimpleGraph Y) : Prop where
  sub : ∀ i, Q i ≤ eligible T M R d i
  removed : ∀ i u, (((T i).R.neighborFinset u \ (Q i).neighborFinset u).card : ℝ) ≤
    L4 d + 2 * √(L4 d)

noncomputable def restrictedSum (Q : I → SimpleGraph Y) (T : I → Payment.Task Y k) (M : SimpleGraph V)
    (R : I → Fin k → Y → Finset V) (d : ℕ) (i : I) (c : Fin k) (u : Y) (x : V) :=
  ∑ v ∈ (Q i).neighborFinset u,
    (1/propShare T d i v) * (R i c v \ M.neighborFinset x).card

lemma Post.filtered_loss (b : Post T M R d q t) (fil : LabelFilter T M R d Q)
    (i : I) (c : Fin k) (u : Y) (x : V) :
    |(∑ v ∈ (T i).R.neighborFinset u, (1/propShare T d i v) * (R i c v).card) -
      restrictedSum Q T M R d i c u x| ≤
      L2 d ^ 12 * (2 * (L4 d + 2 * √(L4 d)) + 1) := by
  let S := (T i).R.neighborFinset u
  let A := (Q i).neighborFinset u
  have hA : A ⊆ S := by
    intro v hv
    rw [mem_neighborFinset] at hv ⊢
    exact (fil.sub i hv).1
  let g v := 1/propShare T d i v
  have hg (v) (hv : v ∈ S) : |g v| ≤ L2 d ^ 12 := by
    have hh := ((b.data i).free ((mem_neighborFinset _ _ _).mp hv)).symm
    obtain ⟨h₁,h₂⟩ := b.weight_bound (i := i) (mem_verts.mpr ⟨u,hh⟩)
    rw [abs_of_pos (show 0 < g v from h₁)]
    exact h₂
  let f v := g v * (R i c v).card
  let e v := g v * (R i c v ∩ M.neighborFinset x).card
  have hs : |∑ v ∈ S \ A, f v| ≤ L2 d ^ 12 * (2 * (L4 d + 2 * √(L4 d))) := by
    have ht (v) (hv : v ∈ S \ A) : |f v| ≤ L2 d ^ 12 * 2 := by
      unfold f
      rw [abs_mul,Nat.abs_cast]
      exact mul_le_mul (hg v (mem_sdiff.mp hv).1) (by exact_mod_cast b.bound i c v)
        (Nat.cast_nonneg _) (by positivity)
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ht).trans ?_)
    rw [sum_const,nsmul_eq_mul,← mul_assoc, mul_comm ((S \ A).card:ℝ),mul_assoc,mul_comm _ (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (fil.removed i u) (by norm_num))
      (by positivity)
  have he : |∑ v ∈ A, e v| ≤ L2 d ^ 12 * 1 := by
    have ht (v) (hv : v ∈ A) : |e v| ≤ L2 d ^ 12 * (R i c v ∩ M.neighborFinset x).card := by
      unfold e
      rw [abs_mul,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right (hg v (hA hv)) (Nat.cast_nonneg _)
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ht).trans ?_)
    rw [← mul_sum,← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast b.mate_total i c x A) (by positivity)
  have hf : restrictedSum Q T M R d i c u x + ∑ v ∈ A, e v = ∑ v ∈ A, f v := by
    unfold restrictedSum
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ ↦ ?_
    unfold e f g
    rw [← mul_add,← Nat.cast_add,card_sdiff_add_card_inter]
  have ht := sum_sdiff hA (f := f)
  change |(∑ v ∈ S, f v) - _| ≤ _
  rw [← ht,← hf,add_sub_assoc,add_sub_cancel_left,mul_add]
  exact (abs_add_le _ _).trans (add_le_add hs he)

lemma Post.filtered_label_mean (b : Post T M R d q t) (s : StageSize d k q)
    (f : LabelFilter T M R d Q)
    (h : Lists Q a l r) (j : Fin n) :
    |(∑ e ∈ star (candidate M R a l r) (.inl j), feeAt T d a l r e) *
      factor (tau d) (.inl j : Point V n) - meanDegree d k| ≤ meanDegree d k / height d ^ 9 := by
  have ha := f.sub _ (h.adj j)
  have he := (b.data (a j)).free ha.1
  have hu : 0 < propShare T d (a j) (l j) :=
    (b.data _).share_pos b.large (mem_verts.mpr ⟨_,he⟩)
  have hv : 0 < propShare T d (a j) (r j) :=
    (b.data _).share_pos b.large (mem_verts.mpr ⟨_,he.symm⟩)
  have hp := b.large.regular.pos
  have hh := b.label_error ha
  unfold feeAt
  rw [Nibble.label_weight]
  refine s.control_error (b.label_weight ha) ⟨sq_nonneg _,pow_le_one₀
    (sub_nonneg.mpr b.large.tau.2) (sub_le_self _ b.large.tau.1)⟩ ?_ (hh.trans ?_)
  · simp only [meanDegree,weights,factor]
    field_simp
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma Post.filtered_end_error (b : Post T M R d q t) (s : StageSize d k q)
    (f : LabelFilter T M R d Q)
    (hx : x ∈ R i c u) :
    |restrictedSum Q T M R d i c u x - 4 * (1 - tau d) * k * propShare T d i u| ≤
      40 * ((k:ℝ) / √(L4 d)) := by
  have h₁ := b.filtered_loss f i c u x
  have h₂ := b.free_sum (b.support_location i c u ⟨x,hx⟩) c
  have h₃ := b.waiting i u
  refine le_trans ?_ s.total_scale
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

lemma Post.filtered_token_mean (b : Post T M R d q t) (s : StageSize d k q)
    (f : LabelFilter T M R d Q)
    (h : Lists Q a l r) (hx : x ∈ R i c u) :
    |(∑ e ∈ star (candidate M R a l r) (.inr x), feeAt T d a l r e) *
      factor (tau d) (.inr x : Point V n) - meanDegree d k| ≤ meanDegree d k / height d ^ 9 := by
  have hu := b.support_location i c u ⟨x,hx⟩
  have hp := b.large.regular.pos
  have hh : 0 < propShare T d i u := (b.data i).share_pos b.large hu
  unfold feeAt
  rw [b.path_sum h hx]
  refine s.control_error (b.end_weight hu)
    ⟨sub_nonneg.mpr b.large.tau.2,sub_le_self 1 b.large.tau.1⟩ ?_ (b.filtered_end_error s f hx)
  simp only [meanDegree,factor]
  field_simp

lemma Post.filtered_cap (b : Post T M R d q t) (s : StageSize d k q)
    (f : LabelFilter T M R d Q) (h : Lists Q a l r) (y : Point V n) :
    ((star (candidate M R a l r) y).card : ℝ) ≤ 20 * k := by
  cases y with
  | inl j =>
    have he : (star (candidate M R a l r) (.inl j)).card =
        (candidate M R a l r j).edgeFinset.card := label_degree _ _
    rw [he]
    exact b.label_cap (f.sub _ (h.adj j))
  | inr x =>
    by_cases hx : ∃ i c u, x ∈ R i c u
    · obtain ⟨i,c,u,hx⟩ := hx
      refine le_trans (Nat.cast_le.mpr (b.star_size h hx)) ?_
      rw [Nat.cast_mul,Nat.cast_ofNat]
      have he := (Nat.cast_le (α := ℝ)).mpr (degree_le_of_le (v := u) ((f.sub i).trans (free_le T M R d i)))
      linarith only [he,b.free_cap s i u]
    · rw [not_used M a l r hx,card_empty,Nat.cast_zero]
      positivity

end LinearArboricity.Cycles.StageRanks
