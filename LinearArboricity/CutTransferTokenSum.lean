import LinearArboricity.CutTransferEligible

/-!
The effect of removing edges and mates on the weighted degree of an
individual token. In the full graph the scalar payment test gives a sum
close to twice the free degree.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Body LinearArboricity.Scale Payment Payment.Job Nibble Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {k : ℕ} {V : Type u} [Fintype V] {I Y : Type*} [Fintype Y]
    {M : SimpleGraph V} {R : I → Fin k → Y → Finset V}
    {T : I → Payment.Task Y k} {i : I} {u v : Y} {c : Fin k} {x : V}
    {d : ℕ} {q t : ℝ}

lemma Post.weight_bound (b : Post T M R d q t) (hu : u ∈ verts (T i).J) :
    0 < 1 / propShare T d i u ∧ 1 / propShare T d i u ≤ L2 d ^ 12 := by
  have hh := b.data i
  have hp := hh.share_pos b.large hu
  refine ⟨one_div_pos.mpr hp,(div_le_iff₀ hp).mpr ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ (pow_pos b.large.regular.pos _)).mp (hh.expander.share_le b.large.regular hu)

lemma Post.free_sum (b : Post T M R d q t) (hu : u ∈ verts (T i).J) (c : Fin k) :
    |(∑ v ∈ (T i).R.neighborFinset u, (1/propShare T d i v) * (R i c v).card) -
      2 * (T i).R.degree u| ≤ 4 * L4 d ^ (-(2:ℝ)/3) * q := by
  let S := (T i).R.neighborFinset u
  let g v := 1/propShare T d i v
  have he (v) (hv : v ∈ S) : g v * ((R i c v).card / (2:ℝ) - propShare T d i v) =
      (g v * (R i c v).card)/2 - 1 := by
    have hh := ((b.data i).free ((mem_neighborFinset _ _ _).mp hv)).symm
    have hp : 0 < propShare T d i v := (b.data i).share_pos b.large (mem_verts.mpr ⟨u,hh⟩)
    rw [mul_sub,← mul_div_assoc,show g v * propShare T d i v = 1 from div_mul_cancel₀ _ hp.ne']
  have hs := b.scalar i c S (2*q) (.inr ⟨u,hu,.inr ⟨rfl,rfl⟩⟩) g (.inr rfl)
  rw [sum_congr rfl he,sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul,mul_one] at hs
  unfold S g at hs
  rw [card_neighborFinset_eq_degree,abs_le] at hs
  rw [abs_le]
  constructor <;> linarith only [hs.1,hs.2]

noncomputable def eligibleSum (T : I → Payment.Task Y k) (M : SimpleGraph V)
    (R : I → Fin k → Y → Finset V) (d : ℕ) (i : I) (c : Fin k) (u : Y) (x : V) :=
  ∑ v ∈ (eligible T M R d i).neighborFinset u,
    (1/propShare T d i v) * (R i c v \ M.neighborFinset x).card

lemma Post.sum_loss (b : Post T M R d q t) [NeZero k] (i : I) (c : Fin k) (u : Y) (x : V) :
    |(∑ v ∈ (T i).R.neighborFinset u, (1/propShare T d i v) * (R i c v).card) -
      eligibleSum T M R d i c u x| ≤
      L2 d ^ 12 * (2 * (L4 d + 2 * √(L4 d)) + 1) := by
  let S := (T i).R.neighborFinset u
  let A := (eligible T M R d i).neighborFinset u
  have hA : A ⊆ S := by
    intro v hv
    rw [mem_neighborFinset] at hv ⊢
    exact hv.1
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
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (b.removed i u) (by norm_num))
      (by positivity)
  have he : |∑ v ∈ A, e v| ≤ L2 d ^ 12 * 1 := by
    have ht (v) (hv : v ∈ A) : |e v| ≤ L2 d ^ 12 * (R i c v ∩ M.neighborFinset x).card := by
      unfold e
      rw [abs_mul,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right (hg v (hA hv)) (Nat.cast_nonneg _)
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ht).trans ?_)
    rw [← mul_sum,← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast b.mate_total i c x A) (by positivity)
  have hf : eligibleSum T M R d i c u x + ∑ v ∈ A, e v = ∑ v ∈ A, f v := by
    unfold eligibleSum
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ ↦ ?_
    unfold e f g
    rw [← mul_add,← Nat.cast_add,card_sdiff_add_card_inter]
  have ht := sum_sdiff hA (f := f)
  change |(∑ v ∈ S, f v) - _| ≤ _
  rw [← ht,← hf,add_sub_assoc,add_sub_cancel_left,mul_add]
  exact (abs_add_le _ _).trans (add_le_add hs he)

end LinearArboricity.Cycles.StageRanks
