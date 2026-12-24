import LinearArboricity.CutTestPortOrientation
import LinearArboricity.CutTransferPorts

/-!
From tested changes of the row masses to the actual ports. The allowance
counts the available test vectors. The error concerns the remaining
deterministic mass changes, column by column.
-/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {V A X Y : Type*} [Fintype V] [Fintype A] [Fintype X] [Fintype Y]
    {W : V → A → ℝ} {r t δ η j j' : ℝ} {n : ℕ} {a b c ξ : V → ℝ}

def Tested (W : V → A → ℝ) (r t : ℝ) (n : ℕ) (a b : V → ℝ) (j δ : ℝ) :=
  ∃ (m : ℕ) (x : Fin m → V → ℝ), (m : ℝ) ≤ j ∧ (∀ i v, |x i v| ≤ r) ∧
    (∀ i, Tests W r t n (x i)) ∧ ∀ u, ∑ v, |b v - a v - ∑ i, x i v| * W v u ≤ δ

def Columns (W : V → A → ℝ) (b : V → ℝ) (η : ℝ) := ∀ u, |∑ v, W v u * b v - 1| ≤ η

lemma Tested.weaken (h : Tested W r t n a b j δ) (hj : j ≤ j') (hδ : δ ≤ η) :
    Tested W r t n a b j' η := by
  obtain ⟨m,x,hx,hs,ht,he⟩ := h
  exact ⟨m,x,hx.trans hj,hs,ht,fun u ↦ (he u).trans hδ⟩

lemma Tested.start (W : V → A → ℝ) (r t : ℝ) (n : ℕ) (a : V → ℝ) :
    Tested W r t n a a 0 0 := by
  exact ⟨0,fun _ _ ↦ 0,by simp,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,by simp⟩

lemma Tested.edit (h : Tested W r t n a b j δ) (hw : ∀ v u, 0 ≤ W v u)
    (he : ∀ u, ∑ v, |c v - b v| * W v u ≤ η) :
    Tested W r t n a c j (δ+η) := by
  obtain ⟨m,x,hx,hs,ht,hh⟩ := h
  refine ⟨m,x,hx,hs,ht,fun u ↦ ?_⟩
  refine le_trans ?_ (add_le_add (hh u) (he u))
  rw [← sum_add_distrib]
  refine sum_le_sum fun v _ ↦ ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (hw _ _)
  convert abs_add_le (b v - a v - ∑ i, x i v) (c v - b v) using 2
  ring

lemma Tested.add (h : Tested W r t n a b j δ) (hb : ∀ v, |ξ v| ≤ r)
    (htest : Tests W r t n ξ) (he : ∀ v, c v = b v + ξ v) :
    Tested W r t n a c (j+1) δ := by
  obtain ⟨m,x,hx,hs,ht,hh⟩ := h
  let y := Fin.cons (α := fun _ ↦ V → ℝ) ξ x
  refine ⟨m+1,y,by push_cast; linarith only [hx],?_,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun u ↦ ?_) i
    · exact hb
    · simpa only [y,Fin.cons_succ] using hs u
  · intro i
    refine Fin.cases ?_ (fun u ↦ ?_) i
    · exact htest
    · simpa only [y,Fin.cons_succ] using ht u
  intro u
  refine le_trans (le_of_eq ?_) (hh u)
  refine sum_congr rfl fun v _ ↦ ?_
  rw [he,Fin.sum_univ_succ]
  simp only [y,Fin.cons_zero,Fin.cons_succ]
  congr 2
  ring

omit [Fintype A] in
lemma Columns.add (h : Columns W b δ) (hξ : ∀ u, |∑ v, W v u * ξ v| ≤ η)
    (he : ∀ v, c v = b v + ξ v) :
    Columns W c (δ+η) := by
  intro u
  simp_rw [he,mul_add,sum_add_distrib]
  rw [add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add (h u) (hξ u))

lemma Tested.transfer {L : Side V X} {R : Side V Y}
    (h : Tested W r t n (grouped L univ) (grouped R univ) j δ) (hj : j ≤ r) :
    Adjustment W L R r t n δ := h.weaken hj le_rfl

end LinearArboricity.Cut

/-!
The bound on the number of copies of a row also bounds the change in its
mass under one random choice. This applies to marking and to orienting.
-/

namespace LinearArboricity.Cut.Draw

variable {V A U : Type*} [Fintype V] [Fintype A]
    {T : V → Finset U} {W : V → A → ℝ} {μ σ r t δ η j : ℝ} {n : ℕ}
    {a b c : V → ℝ} {f : U → Bool}

omit [Fintype V] in
lemma Cells.mark_bound (h : Cells T) (f : U → Bool) (v : V) :
    0 ≤ mark T f v ∧ mark T f v ≤ 2 :=
  ⟨Nat.cast_nonneg _,by
    unfold mark
    exact_mod_cast (card_filter_le _ _).trans (h.rows v)⟩

omit [Fintype V] in
lemma Cells.shift_bound (h : Cells T) (h₁ : 0 ≤ μ) (h₂ : μ ≤ 1) (hs : 0 < σ)
    (hr : 2/σ ≤ r) (f : U → Bool) (v : V) : |shift T μ σ f v| ≤ r := by
  obtain ⟨hl,hu⟩ := h.mark_bound f v
  have he : μ * (T v).card ≤ 2 := (mul_le_of_le_one_left (Nat.cast_nonneg _) h₂).trans
    (by exact_mod_cast h.rows v)
  rw [shift,abs_div,abs_of_pos hs]
  apply le_trans _ hr
  apply div_le_div_of_nonneg_right _ hs.le
  unfold centered
  rw [abs_le]
  constructor <;> linarith only [hl,hu,he,mul_nonneg h₁ (Nat.cast_nonneg (α := ℝ) (T v).card)]

lemma Passed.advance (hh : Passed T W r t μ σ n f) (h : Cells T)
    (h₁ : 0 ≤ μ) (h₂ : μ ≤ 1) (hs : 0 < σ) (hr : 2/σ ≤ r)
    (hA : Tested W r t n a b j δ) (hB : Columns W b η)
    (he : ∀ v, b v = μ * (T v).card / σ) (hc : ∀ v, c v = mark T f v / σ) :
    Tested W r t n a c (j+1) δ ∧ Columns W c (η + 1/r^4/σ) := by
  have ht (v) : c v = b v + shift T μ σ f v := by
    rw [he,hc,shift,centered]
    ring
  refine ⟨hA.add (h.shift_bound h₁ h₂ hs hr f) hh.1 ht,hB.add ?_ ht⟩
  intro u
  simp only [shift,← mul_div_assoc,← Body.sum_div]
  rw [abs_div,abs_of_pos hs]
  exact div_le_div_of_nonneg_right (hh.2 u) hs.le

end LinearArboricity.Cut.Draw

/-!
Rows before the independent orientations. There is one remaining tested
increment in a divided problem. In the undivided problem all copies remain.
-/

namespace LinearArboricity.Cut.Draw

open Body Scale SimpleGraph

variable {V A U X : Type*} [Fintype V] [Fintype A] [Fintype X]
    {J : SimpleGraph V} {B : Finset V} {d : ℕ} {t : ℝ}
    {T : B → Finset U} {W : B → A → ℝ} {a : ∀ v ∈ B, 0 < share d J v}
    {Z : Side B X} {f : U → Bool}

noncomputable def baseMass {Y : Type*} (T : Y → Finset U) (d : ℕ) (v : Y) : ℝ :=
  (T v).card / (2*tau d)

structure Prepared (J : SimpleGraph V) (d : ℕ) (t : ℝ) {B : Finset V}
    (T : B → Finset U) (a : ∀ v ∈ B, 0 < share d J v) (W : B → A → ℝ) : Prop
    extends Cells T where
  tested : Tested W (L3 d^9) t (testRange J d t) (grouped (panel B (share d J) a) univ)
    (baseMass T d) (L3 d^9-1) (1/L3 d^30)
  cols : Columns W (baseMass T d) (1/L3 d^18/2)

structure Limits (d : ℕ) : Prop where
  pos : 0 < tau d
  large : 16 ≤ L3 d^9
  gap : 2/tau d ≤ L3 d^9
  cost : 18*(4/tau d^2) ≤ (L3 d^9)^9
  error : 1/(L3 d^9)^4/tau d ≤ 1/L3 d^18/2

lemma limits (h : 2 ≤ L3 d) : Limits d := by
  have hp : 0 < L3 d := by linarith
  have h₁ : 1 ≤ L3 d := by linarith
  have hp' : 0 < tau d := by unfold tau; positivity
  refine ⟨hp',?_,?_,?_,?_⟩
  · exact (by norm_num : (16:ℝ) ≤ 2^9).trans (pow_le_pow_left₀ (by norm_num) h _)
  · unfold tau
    rw [div_div_eq_mul_div,div_one,pow_succ' (L3 d) 8]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  · have hh : 72 * L3 d ^ 16 ≤ L3 d ^ (9*9) := by
      have ha : 72 ≤ L3 d^7 := (by norm_num : (72:ℝ) ≤ 2^7).trans
        (pow_le_pow_left₀ (by norm_num) h _)
      refine le_trans (mul_le_mul_of_nonneg_right ha (by positivity)) ?_
      rw [← pow_add]
      exact pow_le_pow_right₀ h₁ (by decide)
    unfold tau
    rw [← pow_mul]
    convert hh using 1
    field_simp
    ring
  · have hh : 2 * L3 d ^ 26 ≤ L3 d ^ (9*4) := by
      refine le_trans (mul_le_mul_of_nonneg_right h (by positivity)) ?_
      rw [← pow_succ']
      exact pow_le_pow_right₀ h₁ (by decide)
    unfold tau
    rw [← pow_mul]
    field_simp
    linarith only [hh]

theorem Prepared.full (p : Prepared J d t T a W) (h : Limits d)
    (he : ∀ v, grouped Z univ v = baseMass T d v) :
    PortSide J d t Z a W := by
  have hh : grouped Z univ = baseMass T d := funext he
  refine ⟨fun v ↦ ?_,?_,?_⟩
  · rw [hh,baseMass]
    apply div_le_div₀ (by norm_num) _ h.pos (by linarith only [h.pos])
    exact_mod_cast p.rows v
  · unfold DegreeControl
    rw [hh]
    intro u
    have hc := p.cols u
    exact hc.trans (by linarith only [(abs_nonneg _).trans hc])
  · apply Tested.transfer (j := L3 d^9-1) _ (by linarith)
    rw [hh]
    exact p.tested

theorem Prepared.divided (p : Prepared J d t T a W) (h : Limits d)
    (hf : Passed T W (L3 d^9) t (1/2) (tau d) (testRange J d t) f)
    (he : ∀ v, grouped Z univ v = mark T f v / tau d) :
    PortSide J d t Z a W := by
  obtain ⟨ha,hb⟩ := hf.advance p.toCells (by norm_num) (by norm_num) h.pos h.gap
    p.tested p.cols (fun v ↦ by unfold baseMass; ring) he
  refine ⟨fun v ↦ ?_,fun u ↦ ?_,ha.transfer (by linarith)⟩
  · rw [he]
    exact div_le_div_of_nonneg_right (p.toCells.mark_bound f v).2 h.pos.le
  · exact (hb u).trans (by linarith only [h.error])

end LinearArboricity.Cut.Draw
