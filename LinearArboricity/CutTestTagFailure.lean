import LinearArboricity.CutTestTags
import LinearArboricity.WaitingLinearMean

/-! Failure probabilities for the cut tests on the sign increments of §9.1. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

open Sampling TagTest LocalLemma

variable {U V J : Type*} [Fintype U] [Fintype V] [Fintype J]
    {W : U → V → ℝ} {r t k b : ℝ} {j : ℕ} {g : U → ℝ}
    {m : U → J → ℕ} {c : U → J → ℝ}

theorem tag_test (w : Bounds W r t) (a : Data m c k b) (hr : 36 ≤ r) (hk : 1 ≤ k)
    (hb : b ≤ r^8) (hg : g ∈ vectors W t j) :
    mean (weight (fun _ : J ↦ coin (1/2)))
      (fun x ↦ if Failed r t j g (inc c k x) then 1 else 0) ≤ testWeight r t j ^ 2 :=
  test_fails w.pos (fun _ ↦ coin_pos (by norm_num) (by norm_num)) (fun _ ↦ coin_sum _)
    (inc_mean c k) (tag_influences w a hr hk hb hg)

theorem tag_cost (w : Bounds W r t) (a : Data m c k b) (hr : 36 ≤ r) (hk : 1 ≤ k)
    (hb : b ≤ r^8) (n : ℕ) :
    (∑ i ∈ range n, ∑ g ∈ vectors W t (i+1),
      √(mean (weight (fun _ : J ↦ coin (1/2)))
        (fun x ↦ if Failed r t (i+1) g (inc c k x) then 1 else 0))) ≤
      exp (-(√t/(2*r^22))) := by
  refine le_trans ?_ (w.weight_sum n)
  refine sum_le_sum fun i _ ↦ sum_le_sum fun g hg ↦ ?_
  exact Real.sqrt_le_iff.mpr ⟨(testWeight_pos _ _ _).le, tag_test w a hr hk hb hg⟩

theorem tag_failure (w : Bounds W r t) (a : Data m c k b) (hr : 36 ≤ r) (hk : 1 ≤ k)
    (hb : b ≤ r^8) (n : ℕ) :
    mean (weight (fun _ : J ↦ coin (1/2)))
      (fun x ↦ if Tests W r t n (inc c k x) then 0 else 1) ≤ exp (-(√t/(2*r^22))) :=
  w.fails (fun _ ↦ coin_pos (by norm_num) (by norm_num)) (fun _ ↦ coin_sum _)
    (inc_mean c k) (fun _ _ _ _ hg ↦ tag_influences w a hr hk hb hg)

end LinearArboricity.Cut
