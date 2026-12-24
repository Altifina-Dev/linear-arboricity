import LinearArboricity.CutTransferMarkScale

/-!
The initial masses in a coarse group and all increments down its branch.
The column test is imposed directly on the same matrix as the cut tests.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cut.Draw

open Body Scale Sampling TagTest LocalLemma

variable {V A U : Type*} [Fintype V] [Fintype A] [Fintype U]
    {W : V → A → ℝ} {a b : V → ℝ} {r t δ η j : ℝ} {n : ℕ}

structure Branch (W : V → A → ℝ) (r t : ℝ) (n : ℕ) (a b : V → ℝ) (δ : ℝ) : Prop where
  steps : ∃ (m : ℕ) (ξ : Fin m → V → ℝ), (m : ℝ) ≤ r-2 ∧
    (∀ i v, |ξ i v| ≤ r) ∧ (∀ i, Tests W r t n (ξ i)) ∧
    (∀ i u, |∑ v, W v u * ξ i v| ≤ 1/r^4) ∧
    ∀ v, |b v - a v - ∑ i, ξ i v| ≤ δ

lemma Branch.transfer (h : Branch W r t n a b δ) (w : Bounds W r t)
    (hd : 0 ≤ δ) (ha : Columns W a η) :
    Tested W r t n a b (r-2) (δ*r) ∧ Columns W b (η + r*(1/r^4) + δ*r) := by
  obtain ⟨m,ξ,hn,hξ,ht,hb,he⟩ := h.steps
  let c (v) := a v + ∑ i, ξ i v
  have hh (v) : |b v - c v| ≤ δ := by
    rw [show b v - c v = b v - a v - ∑ i, ξ i v by unfold c; ring]
    exact he v
  have hc := w.uniform_edit hh hd
  refine ⟨⟨m,ξ,hn,hξ,ht,fun u ↦ ?_⟩,Columns.edit ?_ w.nonneg hc⟩
  · have eq (v) : b v - a v - ∑ i, ξ i v = b v - c v := by unfold c; ring
    simp_rw [eq]
    exact hc u
  refine ha.add (ξ := fun v ↦ ∑ i, ξ i v) (fun u ↦ ?_) (fun _ ↦ rfl)
  simp_rw [mul_sum]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ ↦ hb i u)).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (by linarith only [hn]) (by positivity)

lemma column_sq (w : Bounds W r t) (u : A) : ∑ v, W v u ^ 2 ≤ r^2/t := by
  have hh := w.column_sq (some u)
  simp only [Cut.column,mul_pow,Real.sq_sqrt w.time.le,← mul_sum] at hh
  exact (le_div_iff₀ w.time).mpr (by rwa [mul_comm])

lemma sign_column {M : V → U → ℕ} {c : V → U → ℝ} {k l : ℝ}
    (w : Bounds W r t) (d : Data M c k l) (hk : 1 ≤ k) (hl : l ≤ r^8) (u : A) :
    mean (weight (fun _ : U ↦ coin (1/2)))
      (fun x ↦ if 1/r^4 < |∑ v, W v u * inc c k x v| then 1 else 0) ≤
        2 * exp (-(t/r^18)) := by
  have hr := w.pos
  have ht := w.time
  have hp := d.bound
  refine (d.linear_tail (by positivity) (by positivity) (column_sq w u)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp,neg_le_neg_iff]
  calc
    _ = 1*(1/r^4)^2/(r^8*(r^2/t)) := by field_simp
    _ ≤ _ := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hk (sq_nonneg _))
      (by positivity) (mul_le_mul_of_nonneg_right hl (by positivity))

end LinearArboricity.Cut.Draw

namespace LinearArboricity.Cut.Draw

open Body Scale

variable {V A : Type*} [Fintype V] [Fintype A]
    {J : SimpleGraph V} {B : Finset V} {d : ℕ} {t K : ℝ} {M : B → ℕ}
    {W : B → A → ℝ} {a : ∀ v ∈ B, 0 < share d J v}

lemma Branch.raw (h : Branch W (L3 d^9) t (testRange J d t)
    (fun v ↦ share d J v) (fun v ↦ (M v : ℝ)/2) (4/K))
    (w : Bounds W (L3 d^9) t) (hk : L3 d^45 ≤ K)
    (g : Growth 60000000 d) (hd : Ready d)
    (ha : Columns W (fun v ↦ share d J v) (L2 d^12 * (1/L4 d)))
    (a : ∀ v ∈ B, 0 < share d J v) :
    Raw J d t M a W := by
  have ht : 2 ≤ L3 d := (g.one 3).trans (Nat.le_ceil _)
  have he : 1 ≤ L3 d := by linarith
  have hp := zero_lt_one.trans_le he
  have hl := (pow_pos hp _).trans_le g.three_le
  have hp' := (pow_pos hp _).trans_le hk
  obtain ⟨h₁,h₂⟩ := h.transfer w (by positivity) ha
  have h₃ : 4/K*L3 d^9 ≤ 1/L3 d^30/2 := by
    have hm : 8 ≤ L3 d^6 :=
      (by norm_num : (8:ℝ) ≤ 2^6).trans (pow_le_pow_left₀ (by norm_num) ht _)
    have hh := (mul_le_mul_of_nonneg_right hm (pow_pos hp 39).le)
    rw [← pow_add] at hh
    change 8 * L3 d ^ 39 ≤ L3 d ^ 45 at hh
    field_simp
    linarith only [hh,hk]
  have h₄ : L2 d^12 * (1/L4 d) ≤ 1/L3 d^30 := by
    have hs : L2 d^12 ≤ L3 d := (pow_le_pow_right₀ hd.one
      (by decide : 12 ≤ 60000000)).trans g.two_le
    have hh := mul_le_mul_of_nonneg_right hs (pow_pos hp 30).le
    rw [← pow_succ'] at hh
    have hb := (pow_le_pow_right₀ he (by decide : 30+1 ≤ 60000000)).trans g.three_le
    field_simp
    linarith only [hh,hb]
  have h₅ : 1/L3 d^30 ≤ 1/L3 d^27 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ he (by decide))
  have h₆ : L3 d^9 * (1 / (L3 d^9)^4) = 1/L3 d^27 := by field_simp
  have h₇ : 12 * (1/L3 d^27) ≤ 1/L3 d^18 := by
    field_simp
    exact (by norm_num : (12:ℝ) ≤ 2^9).trans (pow_le_pow_left₀ (by norm_num) ht _)
  unfold Raw
  rw [show grouped (panel B (share d J) a) univ = (fun v : B ↦ share d J v) from
    funext (panel_grouped a)]
  have hx : 0 ≤ 1/L3 d^27 := by positivity
  exact ⟨h₁.weaken le_rfl h₃,h₂.weaken (by linarith only [h₃,h₄,h₅,h₆,h₇,hx])⟩

omit [Fintype A] in
lemma panel_columns {η : ℝ} {X : Type*} [Fintype X] (R : Side A X)
    (c : Close (transpose W) R (panel B (share d J) a) η) (h : Function.Surjective R.row) :
    Columns W (fun v ↦ share d J v) η := by
  intro u
  obtain ⟨x,rfl⟩ := h u
  have he : (∑ v, W v (R.row x) * share d J v) =
      level (transpose W) (panel B (share d J) a) univ (R.row x) := rfl
  rw [he,abs_le]
  exact ⟨by linarith only [(c x).1],by linarith only [(c x).2]⟩

end LinearArboricity.Cut.Draw
