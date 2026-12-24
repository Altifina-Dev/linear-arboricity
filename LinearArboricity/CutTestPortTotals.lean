import LinearArboricity.CutTransferRisk

/-!
Scalar tests for the marks. All coefficients are at most Λ₂¹² and
each test has at most twice its scale in rows. The probability bound is
the same as for the cut tests.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open LinearArboricity.Scale Body Cut.Draw

variable {V Y : Type*} [Fintype V] {R : Y → Finset V} {A : Finset Y}
    {d k : ℕ} {q s : ℝ} {g : Y → ℝ}

noncomputable def tol (d : ℕ) (s : ℝ) := s / (2 * L3 d ^ 32)

noncomputable def totalTest (R : Y → Finset V) (A : Finset Y) (g : Y → ℝ) (d : ℕ) (s : ℝ) :
    Cut.Draw.Task V where
  good f := |∑ v ∈ A, g v * centered R (tau d) f v| ≤ tol d s
  scope := A.biUnion R
  risk := togetherCost d

lemma StageSize.sum_tail (h : StageSize d k q) (hs : L3 d ^ 100 ≤ s) :
    L3 d ^ 9 ≤ (tol d s)^2 / (2 * (2 * s * (L2 d^12)^2)) := by
  have hp := h.large.regular.pos
  have ht : 0 < L3 d := by linarith only [h.three]
  have ho : 1 ≤ L3 d := by linarith only [h.three]
  have hx := (pow_pos ht _).trans_le hs
  have hh : L2 d ^ 24 ≤ L3 d := (pow_le_pow_right₀ h.large.regular.one
    (by decide : 24 ≤ 5000)).trans h.large.sizes.two_le
  have hu : 16 * L3 d ^ 73 * L2 d ^ 24 ≤ s := by
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right
      ((by norm_num : (16:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) h.three _))
      (by positivity)) hh (by positivity) (by positivity)) ?_
    rw [← pow_add,← pow_succ]
    exact (pow_le_pow_right₀ ho (by decide : 4 + 73 + 1 ≤ 100)).trans hs
  unfold tol
  field_simp
  linarith only [hu]

omit [Fintype V] in
lemma totalTest.reads (R : Y → Finset V) (A : Finset Y) (g : Y → ℝ) (d : ℕ) (s : ℝ) :
    Sampling.Reads (totalTest R A g d s).bad (totalTest R A g d s).scope := by
  intro f f' he
  have hu (v) (hv : v ∈ A) : centered R (tau d) f v = centered R (tau d) f' v := by
    have hh : (R v).filter (fun x ↦ f x = true) = (R v).filter (fun x ↦ f' x = true) :=
      filter_congr fun x hx ↦ by rw [he x (mem_biUnion.mpr ⟨v,hv,hx⟩)]
    simp only [centered,mark,hh]
  have hh : (∑ v ∈ A, g v * centered R (tau d) f v) =
      ∑ v ∈ A, g v * centered R (tau d) f' v :=
    sum_congr rfl fun v hv ↦ by rw [hu v hv]
  simp only [Task.bad,totalTest,hh]

omit [Fintype V] in
lemma test_rows (c : Cells R) (A : Finset Y) (g : Y → ℝ) (d : ℕ) (s : ℝ) :
    (totalTest R A g d s).scope.card ≤ A.card * 2 :=
  card_biUnion_le.trans ((sum_le_sum (fun v _ ↦ c.rows v)).trans (by simp))

lemma StageSize.tested (h : StageSize d k q) (c : Cells R) (hs : L3 d ^ 100 ≤ s)
    (ha : (A.card : ℝ) ≤ 2*s) (hg : ∀ v ∈ A, |g v| ≤ L2 d ^ 12) :
    (totalTest R A g d s).Checked (tau d) := by
  have h₃ : 0 < L3 d := by linarith only [h.three]
  have hp := h.large.regular.pos
  have ht := (pow_pos h₃ _).trans_le hs
  have hl : Cells (fun v : A ↦ R v) :=
    ⟨fun _ ↦ c.rows _,fun _ _ _ a b ↦ Subtype.ext (c.separate _ _ _ a b)⟩
  have hc : ∑ v : ↥A, g v ^ 2 ≤ 2*s * (L2 d^12)^2 := by
    have hh (v : ↥A) : g v ^ 2 ≤ (L2 d^12)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg v v.property) 2
    refine le_trans (sum_le_sum (fun v _ ↦ hh v)) ?_
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
    exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)
  have he := (hl.independent h.large.tau.1 h.large.tau.2).tail
    (V := ↥A) (g := fun v : ↥A ↦ g v) (B := 2*s*(L2 d^12)^2) (by unfold tol; positivity : 0 ≤ tol d s) (by positivity) hc
  refine ⟨by change 0 ≤ togetherCost d; unfold togetherCost; positivity,h.test_small,
    totalTest.reads _ _ _ _ _,?_⟩
  have hh : (totalTest R A g d s).bad = fun f ↦
      if tol d s < |∑ v : ↥A, g v * centered (fun u : A ↦ R u) (tau d) f v| then 1 else 0 := by
    funext f
    have hi : (∑ v ∈ A, g v * centered R (tau d) f v) =
        ∑ v : ↥A, g v * centered (fun u : A ↦ R u) (tau d) f v := by
      rw [← Finset.sum_attach A]
      simp only [attach_eq_univ]
      rfl
    simp only [Task.bad,totalTest,← not_le,ite_not,hi]
  rw [hh]
  refine he.trans ?_
  change _ ≤ togetherCost d / 2
  rw [togetherCost]
  linarith only [Real.exp_le_exp.mpr (neg_le_neg (h.sum_tail hs)),
    Real.exp_pos (-(L3 d^9))]

end LinearArboricity.Cycles.StageRanks
