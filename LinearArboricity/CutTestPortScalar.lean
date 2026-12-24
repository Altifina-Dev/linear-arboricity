import LinearArboricity.CutTestPortSumEvents

/-!
From the scalar tests to the deviations in (T1), and the estimates
used for both parts of (T4).
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Cut Cut.Draw Body LinearArboricity.Scale Payment Nibble Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {k : ℕ} {V : Type u} [Fintype V] {I Y : Type*} [Fintype Y]
    {M : SimpleGraph V} {R : I → Fin k → Y → Finset V}
    {T : I → Payment.Task Y k} {i : I} {u v : Y} {c : Fin k} {x : V}
    {d n : ℕ} {q t : ℝ} {a : Fin n → I} {l r : Fin n → Y}

variable {X : Finset Y} {f : V → Bool}

lemma StageSize.center_slack (s : StageSize d k q) (y : ℝ) (hy : 0 ≤ y) :
    2*tau d*(L4 d ^ (-(2:ℝ)/3) * y) ≤ tol d y := by
  have hp := s.large.pos
  have hh : 0 < L3 d := by linarith only [s.three]
  have ho : 1 ≤ L3 d := by linarith only [s.three]
  have ht : 4 * L3 d ^ 32 ≤ L4 d ^ ((2:ℝ)/3) := by
    refine le_trans (mul_le_mul_of_nonneg_right
      ((by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ (by norm_num) s.three 2))
      (by positivity)) ?_
    rw [← pow_add]
    refine le_trans (b := √(L4 d)) (Real.le_sqrt_of_sq_le ?_) ?_
    · rw [← pow_mul]
      exact (pow_le_pow_right₀ ho (by decide : (2+32)*2 ≤ 100)).trans s.lower_rows
    · rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le s.large.one (by norm_num)
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 2) s.large.tau.2) (by positivity)) ?_
  rw [tol,neg_div,Real.rpow_neg hp.le]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right ht hy]

structure Sums (T : I → Payment.Task Y k) (R : I → Fin k → Y → Finset V) (X : Finset Y)
    (d : ℕ) (t : ℝ) (f : V → Bool) : Prop where
  good : ∀ z, (sumEvents T R X d t z).good f

lemma Sums.region (a : Sums T R X d t f) (b : Post T M R d q t) (s : StageSize d k q)
    (i : I) (c : Fin k) (A : Finset Y) (y : ℝ)
    (ha : ((A = (T i).A ∨ A = (T i).B) ∧ y = (verts (T i).J).card) ∨
      ∃ v ∈ verts (T i).J, A = (T i).Q.neighborFinset v ∧ y = t)
    (g : Y → ℝ) (hg : (T i).Coefficient d g) :
    |∑ v ∈ A, g v * (mark (R i c) f v - 2*tau d * share d (T i).J v)| ≤ y/L3 d ^ 32 := by
  have hc : ∃ w, g = coefficient (T i) d w := by
    rcases hg with rfl | rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  have hh : |∑ v ∈ A, g v * centered (R i c) (tau d) f v| ≤ tol d y := by
    obtain ⟨w,rfl⟩ := hc
    rcases ha with ⟨rfl|rfl,rfl⟩ | ⟨v,hv,rfl,rfl⟩
    · exact a.good ⟨i,.inr (.inr (c,w,.inl true))⟩
    · exact a.good ⟨i,.inr (.inr (c,w,.inl false))⟩
    · exact a.good ⟨i,.inr (.inr (c,w,.inr ⟨v,hv⟩))⟩
  have hr : (T i).Region q t A y := by
    rcases ha with h | ⟨v,hv,hv'⟩
    · exact Or.inl h
    · exact Or.inr ⟨v,hv,.inl hv'⟩
  have he := b.scalar i c A y hr g hg
  have hy : 0 ≤ y := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans he)
    (Real.rpow_pos_of_pos b.large.pos _)
  have heq (v) : g v * (mark (R i c) f v - 2*tau d * share d (T i).J v) =
      g v * centered (R i c) (tau d) f v +
        2*tau d * (g v * ((R i c v).card / (2:ℝ) - propShare T d i v)) := by
    unfold centered propShare
    ring
  simp_rw [heq]
  rw [sum_add_distrib,← mul_sum]
  refine (abs_add_le _ _).trans (le_trans (add_le_add hh ?_) (by
    exact le_of_eq (show tol d y + tol d y = y/L3 d^32 by unfold tol; ring)))
  rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) b.large.tau.1)]
  exact (mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num) b.large.tau.1)).trans
    (s.center_slack y hy)

lemma Sums.blocked (a : Sums T R X d t f) (b : Post T M R d q t) (i : I) (c : Fin k) :
    ∑ v ∈ X, mark (R i c) f v ≤
      tau d * (∑ v ∈ X, ((R i c v).card : ℝ)) + tol d (verts (T i).J).card := by
  have he (v : Y) (hvx : v ∈ X) (hv : v ∉ X ∩ verts (T i).J) :
      centered (R i c) (tau d) f v = 0 := by
    have hh : R i c v = ∅ := by
      refine not_nonempty_iff_eq_empty.mp (fun h ↦ hv (mem_inter.mpr ⟨hvx,?_⟩))
      exact b.support_location i c v h
    simp [centered,Cut.Draw.mark,hh]
  have hh := a.good ⟨i,.inr (.inl c)⟩
  simp only [sumEvents,totalTest,one_mul] at hh
  rw [sum_subset inter_subset_left he] at hh
  unfold centered at hh
  rw [sum_sub_distrib,← mul_sum,abs_le] at hh
  linarith only [hh.2]

omit [Fintype V] in
lemma Sums.site (a : Sums T R X d t f) (i : I) (u : Y) (hu : u ∈ verts (T i).J) :
    ∑ c, mark (R i c) f u ≤ tau d * (∑ c, ((R i c u).card : ℝ)) + tol d k := by
  have hh := a.good ⟨i,.inl ⟨u,hu⟩⟩
  simp only [sumEvents,totalTest,one_mul,centered,sum_sub_distrib,← mul_sum,abs_le] at hh
  have he : ∀ c, mark (fun j ↦ R i j u) f c = mark (R i c) f u := fun _ ↦ rfl
  simp only [he] at hh
  linarith only [hh.2]

end LinearArboricity.Cycles.StageRanks
