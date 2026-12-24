import LinearArboricity.CutTestPortPathRisk
import LinearArboricity.CutTransferMarkChecks

/-!
Testing exits and windows alongside the other tests. The bounds for
a pair of ends in these statements use only one path per old matching
edge. A test may restrict to a smaller set of exits witnessing the
minimum size.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open LinearArboricity.Scale Body Cut.Draw

variable {V Y E : Type*} [Fintype V] [Fintype Y] [Fintype E] {M : SimpleGraph V}
    {X : E → Finset (Sym2 V)} {W : Y → Finset (Sym2 V)} {q : ℝ} {d k : ℕ}

structure ExitTests (M : SimpleGraph V) (X : E → Finset (Sym2 V)) (d : ℕ) : Prop where
  old : ∀ i, X i ⊆ M.edgeFinset
  lower : ∀ i, (d:ℝ)/L2 d^230 ≤ (X i).card
  upper : ∀ i, (X i).card ≤ d
  occurs : ∀ x, ((univ.filter fun i ↦ x ∈ pathEnds (X i)).card:ℝ) ≤ exp (√(d:ℝ))

structure WindowTests (M : SimpleGraph V) (W : Y → Finset (Sym2 V)) (d k : ℕ) : Prop where
  old : ∀ i, W i ⊆ M.edgeFinset
  size : ∀ i, (W i).card ≤ k
  occurs : ∀ x, ((univ.filter fun i ↦ x ∈ pathEnds (W i)).card:ℝ) ≤ (n0 d:ℝ)^3

noncomputable def exitEvents (X : E → Finset (Sym2 V)) (d : ℕ) (i : E) :=
  pairTest (X i) (tau d) (X i).card

noncomputable def windowEvents (W : Y → Finset (Sym2 V)) (d k : ℕ) (i : Y) :=
  pairTest (W i) (tau d) k

lemma ExitTests.checked (a : ExitTests M X d) (h : ∀ x, M.degree x ≤ 1) (s : StageSize d k q) :
    Checked (exitEvents X d) (tau d) (width d) (togetherCost d) := by
  have ht : 0 ≤ togetherCost d := by unfold togetherCost; positivity
  have hu : exp (-(√(d:ℝ))) * togetherCost d < 1 :=
    (mul_le_of_le_one_left ht (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (Real.sqrt_nonneg _)))).trans_lt s.test_small
  have hc : exp (√(d:ℝ)) * (exp (-(√(d:ℝ))) * togetherCost d) ≤ togetherCost d := by
    rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  have hv : ∀ i, (exitEvents X d i).Checked (tau d) := by
    intro i
    exact pair_checked (a.old i) h s.large.tau.1 s.large.tau.2 (a := (X i).card) le_rfl
      ((s.exit_cost (a.lower i)).trans_lt hu)
  have he : ∀ i, ((exitEvents X d i).scope.card : ℝ) ≤ width d := by
    intro i
    change ((pathEnds (X i)).card:ℝ) ≤ width d
    refine le_trans (Nat.cast_le.mpr (pair_size (X i))) (le_trans ?_ s.scope_bound.1)
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm]
    exact mul_le_mul (by norm_num) (Nat.cast_le.mpr ((a.upper i).trans s.large.dom))
      (Nat.cast_nonneg _) (by norm_num)
  have hw : ∀ i, (exitEvents X d i).risk ≤ exp (-(√(d:ℝ))) * togetherCost d :=
    fun i ↦ s.exit_cost (a.lower i)
  have hz := Checked.uniform (T := exitEvents X d) hv he a.occurs
    (mul_nonneg (Real.exp_pos _).le ht) hw
  exact ⟨hz.valid,hz.row,fun x ↦ (hz.col x).trans hc⟩

lemma WindowTests.checked (a : WindowTests M W d k) (h : ∀ x, M.degree x ≤ 1)
    (s : StageSize d k q) :
    Checked (windowEvents W d k) (tau d) (width d) ((n0 d:ℝ)^3 * togetherCost d) := by
  have ht : 0 ≤ togetherCost d := by unfold togetherCost; positivity
  refine Checked.uniform (T := windowEvents W d k) (fun i ↦ pair_checked (a.old i) h s.large.tau.1 s.large.tau.2
    (Nat.cast_le.mpr (a.size i)) (s.window_cost.trans_lt s.test_small)) ?_ a.occurs ht
      (fun _ ↦ s.window_cost)
  intro i
  refine le_trans (Nat.cast_le.mpr (pair_size (W i))) (le_trans ?_ s.scope_bound.1)
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm]
  exact mul_le_mul (by norm_num) (Nat.cast_le.mpr ((a.size i).trans
    (s.small.trans s.large.dom))) (Nat.cast_nonneg _) (by norm_num)

lemma ExitTests.retained (a : ExitTests M X d) (i : E) {f : V → Bool}
    (h : (exitEvents X d i).good f) :
    tau d^2 * d / L2 d ^ 230 / 2 ≤ ((markedPairs (X i) f).card:ℝ) := by
  change |((markedPairs (X i) f).card:ℝ) - (X i).card*tau d^2| ≤ tau d^2*(X i).card/2 at h
  have hh := mul_le_mul_of_nonneg_left (a.lower i) (sq_nonneg (tau d))
  rw [← mul_div_assoc] at hh
  linarith only [hh,(abs_le.mp h).1]

lemma WindowTests.selected (a : WindowTests M W d k) (i : Y) {f : V → Bool}
    (h : (windowEvents W d k i).good f) :
    ((markedPairs (W i) f).card:ℝ) ≤ 4*tau d^2*k := by
  change |((markedPairs (W i) f).card:ℝ) - (W i).card*tau d^2| ≤ tau d^2*k/2 at h
  have hh := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr (a.size i))
    (sq_nonneg (tau d))
  linarith only [hh,(abs_le.mp h).2,mul_nonneg (sq_nonneg (tau d)) (Nat.cast_nonneg (α := ℝ) k)]

end LinearArboricity.Cycles.StageRanks
