import LinearArboricity.CutTransferTokenSum
import LinearArboricity.CutTransferStageSize

/-!
Expected weighted degrees in the triple matching. The means for labels
count two unmarked ends. The means for tokens count one, as the token
whose degree is being tested is assumed unmarked.
-/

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

lemma StageSize.control_error (s : StageSize d k q) {w z z' f : ℝ} (hw : 0 ≤ w ∧ w ≤ 1)
    (hf : 0 ≤ f ∧ f ≤ 1) (he : w * z' * f = meanDegree d k)
    (hz : |z-z'| ≤ 40 * ((k:ℝ) / √(L4 d))) :
    |w * z * f - meanDegree d k| ≤ meanDegree d k / height d ^ 9 := by
  refine le_trans ?_ (hz.trans s.deviation)
  rw [← he,← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg hw.1,abs_of_nonneg hf.1]
  exact (mul_le_of_le_one_right (mul_nonneg hw.1 (abs_nonneg _)) hf.2).trans
    (mul_le_of_le_one_left (abs_nonneg _) hw.2)

lemma Post.end_weight (b : Post T M R d q t) (hu : u ∈ verts (T i).J) :
    0 ≤ 1 / (L2 d^24 * propShare T d i u) ∧ 1 / (L2 d^24 * propShare T d i u) ≤ 1 := by
  have hp := b.large.regular.pos
  have hh : 0 < propShare T d i u := (b.data i).share_pos b.large hu
  refine ⟨by positivity,?_⟩
  rw [div_le_one (by positivity)]
  have he := (b.weight_bound hu).2.trans
    (pow_le_pow_right₀ b.large.regular.one (by decide : 12 ≤ 24))
  exact (div_le_iff₀ hh).mp he

lemma Post.label_weight (b : Post T M R d q t) (ha : (eligible T M R d i).Adj u v) :
    0 ≤ 1 / (L2 d^24 * propShare T d i u * propShare T d i v) ∧
      1 / (L2 d^24 * propShare T d i u * propShare T d i v) ≤ 1 := by
  have h₀ := (b.data i).free ha.1
  have hu := mem_verts.mpr ⟨v,h₀⟩
  have hv := mem_verts.mpr ⟨u,h₀.symm⟩
  have hp := b.large.regular.pos
  have hl : 0 < propShare T d i u := (b.data i).share_pos b.large hu
  have hr : 0 < propShare T d i v := (b.data i).share_pos b.large hv
  refine ⟨by positivity,?_⟩
  rw [div_le_one (by positivity),mul_assoc]
  have he := mul_le_mul (b.weight_bound (i := i) hu).2 (b.weight_bound (i := i) hv).2
    (one_div_pos.mpr hr).le (by positivity)
  rw [div_mul_div_comm,one_mul,← pow_add] at he
  exact (div_le_iff₀ (mul_pos hl hr)).mp he

noncomputable def feeAt (T : I → Payment.Task Y k) (d : ℕ) (a : Fin n → I) (l r : Fin n → Y)
    (e : Link V n) := weights (L2 d^24) (propShare T d) a l r e.1

lemma Post.label_mean (b : Post T M R d q t) (s : StageSize d k q)
    (h : Lists (eligible T M R d) a l r) (j : Fin n) :
    |(∑ e ∈ star (candidate M R a l r) (.inl j), feeAt T d a l r e) *
      factor (tau d) (.inl j : Point V n) - meanDegree d k| ≤ meanDegree d k / height d ^ 9 := by
  have ha := h.adj j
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

lemma Post.end_error (b : Post T M R d q t) (s : StageSize d k q)
    (hx : x ∈ R i c u) :
    |eligibleSum T M R d i c u x - 4 * (1 - tau d) * k * propShare T d i u| ≤
      40 * ((k:ℝ) / √(L4 d)) := by
  haveI : NeZero k := ⟨ne_of_gt (Nat.cast_pos.mp s.positive)⟩
  have h₁ := b.sum_loss i c u x
  have h₂ := b.free_sum (b.support_location i c u ⟨x,hx⟩) c
  have h₃ := b.waiting i u
  refine le_trans ?_ s.total_scale
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

lemma Post.token_mean (b : Post T M R d q t) (s : StageSize d k q)
    (h : Lists (eligible T M R d) a l r) (hx : x ∈ R i c u) :
    |(∑ e ∈ star (candidate M R a l r) (.inr x), feeAt T d a l r e) *
      factor (tau d) (.inr x : Point V n) - meanDegree d k| ≤ meanDegree d k / height d ^ 9 := by
  have hu := b.support_location i c u ⟨x,hx⟩
  have hp := b.large.regular.pos
  have hh : 0 < propShare T d i u := (b.data i).share_pos b.large hu
  unfold feeAt
  rw [b.path_sum h hx]
  refine s.control_error (b.end_weight hu)
    ⟨sub_nonneg.mpr b.large.tau.2,sub_le_self 1 b.large.tau.1⟩ ?_ (b.end_error s hx)
  simp only [meanDegree,factor]
  field_simp

end LinearArboricity.Cycles.StageRanks
