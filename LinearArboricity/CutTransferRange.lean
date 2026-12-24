import LinearArboricity.CutTransferExpected

/-!
The degree cap for all triples and the comparison of the matching scale
with the two distinct control scales of §11.2.1.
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

namespace StageSize

variable (s : StageSize d k q)
include s

lemma upper : meanDegree d k ≤ (k:ℝ) / L2 d ^ 12 := by
  have hp := s.large.regular.pos
  have h₁ := pow_le_one₀ (sub_nonneg.mpr s.large.tau.2) (sub_le_self 1 s.large.tau.1) (n := 2)
  have hc : 4 * (1 - tau d)^2 ≤ L2 d ^ 12 := by
    have hh := le_self_pow₀ s.large.regular.one (by decide : 12 ≠ 0)
    linarith only [s.large.regular.scale,hh,h₁]
  unfold meanDegree
  rw [show 24 = 12 + 12 by rfl,pow_add,← div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [div_le_iff₀ (by positivity),mul_comm (k:ℝ)]
  exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)

lemma cap : meanDegree d k ≤ (k : ℝ) :=
  s.upper.trans (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ s.large.regular.one))

lemma side {J : SimpleGraph Y} (h : Expander J d) :
    meanDegree d k ≤ (verts J).card :=
  s.upper.trans ((div_le_div_of_nonneg_right (Nat.cast_le.mpr s.small) (by positivity)).trans h.order)

lemma ambient : (n0 d:ℝ)^3 ≤ exp (height d) := by
  have he : 2 ≤ L3 d := (s.large.growth.one _).trans (Nat.le_ceil _)
  have hh : L2 d ^ 2004 ≤ height d := by
    refine le_trans (pow_le_pow_right₀ s.large.regular.one (by decide : 2004 ≤ 5000)) ?_
    exact s.large.sizes.two_le.trans
      ((le_self_pow₀ (by linarith : 1 ≤ L3 d) (by decide : 25 ≠ 0)).trans s.high_enough)
  have hn := s.large.regular.dpos.trans_le (Nat.cast_le.mpr s.large.dom)
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  norm_num
  linarith only [s.large.times,hh,zero_le_one.trans (s.large.regular.one.trans s.large.scale)]

lemma compare : (80:ℝ) * n0 d ≤ exp (height d) := by
  have hh := s.large.bounds.large
  have ht : 80 ≤ (n0 d:ℝ)^2 := by nlinarith only [hh]
  exact (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans s.ambient

lemma k_large : 20 * (k:ℝ) ≤ exp (height d) :=
  le_trans (mul_le_mul (by norm_num) (Nat.cast_le.mpr (s.small.trans s.large.dom))
    (Nat.cast_nonneg _) (by norm_num)) s.compare

end StageSize

lemma Post.free_cap (b : Post T M R d q t) (s : StageSize d k q) (i : I) (u : Y) :
    ((T i).R.degree u : ℝ) ≤ 10*k := by
  have hp := b.large.tau
  have h₁ : 2 * (1-tau d) * k * propShare T d i u ≤ 2 * k := by
    refine (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num)
      (sub_nonneg.mpr hp.2)) (Nat.cast_nonneg _)) ((b.data i).share_upper b.large u)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
      (sub_le_self _ hp.1)) (Nat.cast_nonneg _)
  have h₂ := Real.rpow_le_one_of_one_le_of_nonpos b.large.one (by norm_num : -(3:ℝ)/4 ≤ 0)
  have he := mul_le_mul_of_nonneg_right h₂ (s.positive.trans_le s.low).le
  linarith only [h₁,he,(abs_le.mp (b.waiting i u)).2,s.high]

lemma Post.label_cap (b : Post T M R d q t) (ha : (eligible T M R d i).Adj u v) :
    ((pairs M R i u v).edgeFinset.card : ℝ) ≤ 20 * k := by
  have hs : (1:ℝ) ≤ √(L4 d) := Real.one_le_sqrt.mpr b.large.one
  have hh : 4 * k * propShare T d i u * propShare T d i v ≤ 4 * k :=
    (mul_le_of_le_one_right (mul_nonneg (by positivity)
      (share_nonneg b.large.regular (T i).J u)) ((b.data i).share_upper b.large v)).trans
      (mul_le_of_le_one_right (by positivity) ((b.data i).share_upper b.large u))
  have he := div_le_self (by positivity : 0 ≤ 12*(k:ℝ)) hs
  linarith only [hh,he,(abs_le.mp (b.label_error ha)).2,Nat.cast_nonneg (α := ℝ) k]

lemma Post.degree_cap (b : Post T M R d q t) (s : StageSize d k q)
    (h : Lists (eligible T M R d) a l r) (y : Point V n) :
    ((star (candidate M R a l r) y).card : ℝ) ≤ 20 * k := by
  cases y with
  | inl j =>
    have he : (star (candidate M R a l r) (.inl j)).card =
        (candidate M R a l r j).edgeFinset.card := label_degree _ _
    rw [he]
    exact b.label_cap (h.adj j)
  | inr x =>
    by_cases hx : ∃ i c u, x ∈ R i c u
    · obtain ⟨i,c,u,hx⟩ := hx
      refine le_trans (Nat.cast_le.mpr (b.star_size h hx)) ?_
      rw [Nat.cast_mul,Nat.cast_ofNat]
      have he := (Nat.cast_le (α := ℝ)).mpr (degree_le_of_le (v := u) (free_le T M R d i))
      linarith only [he,b.free_cap s i u]
    · rw [not_used M a l r hx,card_empty,Nat.cast_zero]
      positivity

end LinearArboricity.Cycles.StageRanks
