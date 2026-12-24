import LinearArboricity.CutTestPortCost
import LinearArboricity.CutTransferOrientation

/-! Independent token marks and the independent orientations of the outside paths. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut.Draw

open Sampling Join LocalLemma

variable {V U : Type*} [Fintype U] {T : V → Finset U} {p : U → U} {μ : ℝ}

structure Cells (T : V → Finset U) : Prop where
  rows : ∀ v, (T v).card ≤ 2
  separate : ∀ v w u, u ∈ T v → u ∈ T w → v = w

theorem Cells.independent (h : Cells T) (h₁ : 0 ≤ μ) (h₂ : μ ≤ 1) :
    Scheme T id id μ μ := by
  refine ⟨h.rows,h.separate,?_,fun _ _ _ a ↦ a,?_,h₁,h₂⟩
  · intro j
    rw [show (univ.filter fun u : U ↦ id u = j) = {j} by ext; simp]
    simp
  intro u
  change mean (weight (fun _ : U ↦ coin μ)) (fun x ↦ if x u then 1 else 0) = μ
  rw [mean_coordinate (p := fun _ : U ↦ coin μ) (fun _ ↦ coin_sum _) u
    (fun z ↦ if z then 1 else 0)]
  simp [mean,coin]

noncomputable def lead (p : U → U) (u : U) : Bool :=
  decide (Fintype.equivFin U u < Fintype.equivFin U (p u))

noncomputable def index (p : U → U) (u : U) : U :=
  if lead p u then u else p u

noncomputable def orient (p : U → U) (x : U → Bool) (u : U) : Bool :=
  if lead p u then x (index p u) else !(x (index p u))

noncomputable def selected (p : U → U) (z : Bool) (x : U → Bool) (u : U) :=
  decide (orient p x u = z)

lemma lead_swap (h : Pairing p) (u : U) : lead p (p u) = !lead p u := by
  have hn : Fintype.equivFin U (p u) ≠ Fintype.equivFin U u :=
    fun e ↦ h.free u ((Fintype.equivFin U).injective e)
  rcases lt_or_gt_of_ne hn with h₁ | h₁ <;> simp [lead,h.inverse _,h₁,not_lt.mpr h₁.le]

lemma index_swap (h : Pairing p) (u : U) : index p (p u) = index p u := by
  unfold index
  rw [lead_swap h,h.inverse _]
  cases lead p u <;> rfl

lemma oriented (h : Pairing p) (x : U → Bool) (u : U) :
    orient p x (p u) ≠ orient p x u := by
  unfold orient
  rw [lead_swap h,index_swap h]
  cases lead p u <;> cases x (index p u) <;> decide

lemma pair_fiber (h : Pairing p) (j : U) :
    (univ.filter fun u ↦ index p u = j).card ≤ 2 := by
  have hs : (univ.filter fun u ↦ index p u = j) ⊆ {j,p j} := by
    intro u hu
    have hh := (mem_filter.mp hu).2
    unfold index at hh
    split at hh
    · simp [← hh]
    · simp [← hh,h.inverse _]
  exact (card_le_card hs).trans (by simp [Ne.symm (h.free j)])

theorem Cells.direction (a : Cells T) (h : Pairing p) (z : Bool) :
    Scheme T (index p) (selected p z) (1/2) (1/2) := by
  refine ⟨a.rows,a.separate,pair_fiber h,?_,?_,by norm_num,by norm_num⟩
  · intro u x y he
    simp only [selected,orient,he]
  intro u
  let g (b : Bool) := if (if lead p u then b else !b) = z then (1:ℝ) else 0
  have he (x : U → Bool) : (if selected p z x u then (1:ℝ) else 0) = g (x (index p u)) := by
    simp [selected,g,orient]
  simp_rw [he]
  rw [mean_coordinate (p := fun _ : U ↦ coin (1/2)) (fun _ ↦ coin_sum _) _ g]
  unfold g
  cases lead p u <;> cases z <;> norm_num [mean,coin]

end LinearArboricity.Cut.Draw

/-! Each draw meets all cut and column tests at a total cost of at most 3 exp(-r). -/

namespace LinearArboricity.Cut.Draw

open Sampling Join LocalLemma

variable {V U J A : Type*} [Fintype V] [Fintype U] [Fintype J] [Fintype A]
    {T : V → Finset U} {key : U → J} {pick : (J → Bool) → U → Bool} {p μ : ℝ}
    {W : V → A → ℝ} {r t σ : ℝ} {n : ℕ} {f : U → Bool}

noncomputable def fee (T : V → Finset U) (W : V → A → ℝ) (r t μ σ : ℝ) (n : ℕ)
    (f : U → Bool) : ℝ :=
  (if Tests W r t n (shift T μ σ f) then 0 else 1) +
    ∑ v, if 1/r^4 < |∑ u, W u v * centered T μ f u| then 1 else 0

def Passed (T : V → Finset U) (W : V → A → ℝ) (r t μ σ : ℝ) (n : ℕ) (f : U → Bool) :=
  Tests W r t n (shift T μ σ f) ∧ ∀ v, |∑ u, W u v * centered T μ f u| ≤ 1/r^4

omit [Fintype U] in
lemma fee_nonneg (T : V → Finset U) (W : V → A → ℝ) (r t μ σ : ℝ) (n : ℕ) (f : U → Bool) :
    0 ≤ fee T W r t μ σ n f :=
  add_nonneg (by split <;> norm_num) (sum_nonneg fun _ _ ↦ by split <;> norm_num)

omit [Fintype U] in
lemma passed_of_fee (h : fee T W r t μ σ n f < 1) : Passed T W r t μ σ n f := by
  let L (v) : ℝ := if 1/r^4 < |∑ u, W u v * centered T μ f u| then 1 else 0
  have hn v : 0 ≤ L v := by unfold L; split <;> norm_num
  change (if Tests W r t n (shift T μ σ f) then 0 else (1:ℝ)) + ∑ v, L v < 1 at h
  split at h
  · rename_i ht
    rw [zero_add] at h
    refine ⟨ht,fun v ↦ le_of_not_gt fun hv ↦ ?_⟩
    have hh := lt_of_le_of_lt (single_le_sum (f := L) (fun u _ ↦ hn u) (mem_univ v)) h
    unfold L at hh
    rw [if_pos hv] at hh
    exact (lt_irrefl _ hh)
  · exact (not_lt.mpr (le_add_of_nonneg_right (sum_nonneg fun v _ ↦ hn v)) h).elim

lemma Scheme.column (a : Scheme T key pick p μ) (w : Bounds W r t) (v : A) :
    mean (weight (fun _ : J ↦ coin p))
      (fun x ↦ if 1/r^4 < |∑ u, W u v * centered T μ (pick x) u| then 1 else 0) ≤
        2 * exp (-(2*r)) := by
  have hr := w.pos
  have ht := w.time
  have hs : ∑ u, W u v ^ 2 ≤ r^2/t := by
    have hh := w.column_sq (some v)
    simp only [Cut.column,mul_pow,Real.sq_sqrt ht.le,← mul_sum] at hh
    exact (le_div_iff₀ ht).mpr (by rwa [mul_comm])
  refine (a.tail (by positivity) (by positivity) hs).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp,neg_le_neg_iff]
  have hh : 4*r^11 ≤ t := by
    calc
      _ ≤ r^2 * r^11 :=
        mul_le_mul_of_nonneg_right (by nlinarith only [w.large]) (by positivity)
      _ ≤ t := by rw [← pow_add]; exact (pow_le_pow_right₀ w.one (by decide : 2+11 ≤ 100)).trans w.size
  field_simp
  linarith only [hh]

theorem Scheme.budget (a : Scheme T key pick p μ) (w : Bounds W r t)
    (hs : 18*(4/σ^2) ≤ r^9) (n : ℕ) :
    mean (weight (fun _ : J ↦ coin p)) (fun x ↦ fee T W r t μ σ n (pick x)) ≤
      3 * exp (-r) := by
  unfold fee
  rw [mean_add,mean_sum]
  have hc : exp (-(√t/(2*r^22))) ≤ exp (-r) := by
    rw [exp_le_exp,neg_le_neg_iff,mul_comm 2,← div_div]
    linarith only [w.room,w.large]
  refine (add_le_add ((a.failure w hs n).trans hc)
    (sum_le_sum (fun v _ ↦ a.column w v))).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,mul_left_comm]
  have hh := mul_le_mul_of_nonneg_right w.columns (exp_pos (-(2*r))).le
  rw [← exp_add,show r + -(2*r) = -r by ring] at hh
  linarith only [hh]

end LinearArboricity.Cut.Draw

/-! The two sides and two directions use the same choice of orientations. -/

namespace LinearArboricity.Cut.Draw

open Sampling Join LocalLemma

variable {V U A : Type*} [Fintype V] [Fintype U] [Fintype A]
    {T : V → Finset U} {T' : A → Finset U} {p : U → U}
    {W : V → A → ℝ} {r t σ : ℝ} {n : ℕ}

theorem choose (a : Cells T) (b : Cells T') (h : Pairing p)
    (w : Bounds W r t) (w' : Bounds (transpose W) r t)
    (hr : 16 ≤ r) (hs : 18*(4/σ^2) ≤ r^9) (n : ℕ) :
    ∃ f : U → Bool, (∀ u, f (p u) ≠ f u) ∧ ∀ z : Bool,
      Passed T W r t (1/2) σ n (fun u ↦ decide (f u = z)) ∧
      Passed T' (transpose W) r t (1/2) σ n (fun u ↦ decide (f u = z)) := by
  let L z (x : U → Bool) := fee T W r t (1/2) σ n (selected p z x)
  let R z (x : U → Bool) := fee T' (transpose W) r t (1/2) σ n (selected p z x)
  let F (x : U → Bool) := ∑ z : Bool, (L z x + R z x)
  let P := weight (fun _ : U ↦ coin (1/2))
  have hL z : mean P (L z) ≤ 3 * exp (-r) := (a.direction h z).budget w hs n
  have hR z : mean P (R z) ≤ 3 * exp (-r) := (b.direction h z).budget w' hs n
  have h₁ : mean P F < 1 := by
    unfold F
    rw [mean_sum]
    simp_rw [mean_add]
    refine lt_of_le_of_lt (sum_le_sum (fun z _ ↦ add_le_add (hL z) (hR z))) ?_
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_bool,exp_neg]
    push_cast
    rw [show 2 * (3 * (exp r)⁻¹ + 3 * (exp r)⁻¹) = 12/exp r by ring,
      div_lt_one (exp_pos _)]
    linarith only [Real.add_one_le_exp r,hr]
  have hx : ∃ x, F x < 1 := by
    by_contra! hh
    have hp : ∀ x, 0 ≤ P x :=
      fun x ↦ prod_nonneg fun _ _ ↦ coin_pos (by norm_num) (by norm_num) _
    have ht : ∑ x, P x = 1 := weight_sum (fun _ ↦ coin_sum _)
    exact (not_lt.mpr ((mean_const ht 1).symm.le.trans (mean_le hp hh))) h₁
  obtain ⟨x,hx⟩ := hx
  refine ⟨orient p x,oriented h x,fun z ↦ ?_⟩
  have hl z : 0 ≤ L z x := fee_nonneg _ _ _ _ _ _ _ _
  have hr z : 0 ≤ R z x := fee_nonneg _ _ _ _ _ _ _ _
  have hh : L z x + R z x < 1 := lt_of_le_of_lt (single_le_sum
    (f := fun z ↦ L z x + R z x) (fun u _ ↦ add_nonneg (hl u) (hr u)) (mem_univ z)) hx
  exact ⟨passed_of_fee (lt_of_le_of_lt (le_add_of_nonneg_right (hr z)) hh),
    passed_of_fee (lt_of_le_of_lt (le_add_of_nonneg_left (hl z)) hh)⟩

end LinearArboricity.Cut.Draw
