import LinearArboricity.CutTransferTested

/-! Small deterministic changes accumulate in each column, with their full absolute size. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cut

variable {V A : Type*} [Fintype V] [Fintype A]
    {W : V → A → ℝ} {a b c : V → ℝ} {r t δ η j : ℝ} {n : ℕ}

def Correction (W : V → A → ℝ) (b c : V → ℝ) (η : ℝ) :=
  ∀ u, ∑ v, |c v - b v| * W v u ≤ η

omit [Fintype A] in
lemma Columns.edit (h : Columns W b δ) (hw : ∀ v u, 0 ≤ W v u)
    (he : Correction W b c η) : Columns W c (δ+η) := by
  refine h.add (ξ := fun v ↦ c v - b v) ?_ (fun _ ↦ by ring)
  intro u
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (he u))
  exact sum_le_sum fun v _ ↦ by rw [abs_mul,abs_of_nonneg (hw _ _),mul_comm]

omit [Fintype A] in
lemma Columns.weaken (h : Columns W b δ) (he : δ ≤ η) : Columns W b η :=
  fun u ↦ (h u).trans he

lemma Bounds.uniform_edit (w : Bounds W r t) (h : ∀ v, |c v - b v| ≤ δ)
    (hd : 0 ≤ δ) : Correction W b c (δ*r) := by
  intro u
  refine le_trans (sum_le_sum (fun v _ ↦ mul_le_mul_of_nonneg_right (h v) (w.nonneg v u))) ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (w.sums _) hd

lemma Bounds.edit_neighbors (w : Bounds W r t) (S : A → Finset V)
    (hw : ∀ u v, W v u ≠ 0 → v ∈ S u)
    (he : ∀ u, ∑ v ∈ S u, |c v - b v| ≤ η) :
    Correction W b c (η*(r/t)) := by
  intro u
  have hr := w.pos
  have ht := w.time
  rw [← sum_subset (subset_univ (S u)) (f := fun v ↦ |c v - b v| * W v u)
    (fun v _ hv ↦ by dsimp only; rw [not_not.mp (mt (hw u v) hv),mul_zero])]
  refine le_trans (sum_le_sum (fun v _ ↦ mul_le_mul_of_nonneg_left (w.entries v u)
    (abs_nonneg (c v - b v)))) ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (he _) (by positivity)

end LinearArboricity.Cut

/-! Scales for one cancellation, mark and addition of previously unmatched tokens. -/

namespace LinearArboricity.Cut.Draw

open Body Scale

variable {d : ℕ} {h : ℝ}

structure MarkScale (d : ℕ) (h : ℝ) : Prop where
  limits : Limits d
  low : tau d ≤ 1
  height : 0 < h
  large : 0 < L4 d
  cuts : (1/L3 d^30/2 + L3 d^9/(2*L4 d)) + 8*L3 d^9/(tau d*h) ≤ 1/L3 d^30
  degree : (1/L3 d^18/4 + L3 d^9/(2*L4 d)) + 1/(L3 d^9)^4/(2*tau d) +
    8*L3 d^9/(tau d*h) ≤ 1/L3 d^18/2

lemma mark_scale (g : Growth 60000000 d) (hh : L3 d^60 ≤ h) : MarkScale d h := by
  have ht : 2 ≤ L3 d := (g.one 3).trans (Nat.le_ceil _)
  have he : 1 ≤ L3 d := by linarith
  have hp := zero_lt_one.trans_le he
  have hv := (pow_pos hp _).trans_le hh
  have hl := (pow_pos hp _).trans_le g.three_le
  have hm : 64 ≤ L3 d ^ 6 :=
    (by norm_num : (64:ℝ) ≤ 2^6).trans (pow_le_pow_left₀ (by norm_num) ht _)
  have hu : 64 * L3 d^47 ≤ L3 d^60 := by
    refine le_trans (mul_le_mul_of_nonneg_right hm (by positivity)) ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ he (by decide)
  have hk : 4 * L3 d^39 ≤ L4 d := by
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith only [hm] : 4 ≤ L3 d^6)
      (by positivity)) ?_
    rw [← pow_add]
    exact (pow_le_pow_right₀ he (by decide : 6+39 ≤ 60000000)).trans g.three_le
  have h₁ : L3 d^9/(2*L4 d) ≤ 1/L3 d^30/8 := by field_simp; linarith only [hk]
  have h₂ : 8*L3 d^9/(tau d*h) ≤ 1/L3 d^30/8 := by
    unfold tau
    field_simp
    linarith only [hu,hh]
  have h₃ : 1/(L3 d^9)^4/(2*tau d) ≤ 1/L3 d^18/8 := by
    have hh' : 4 * L3 d^26 ≤ L3 d^(9*4) := by
      refine le_trans (mul_le_mul_of_nonneg_right (by linarith only [hm] : 4 ≤ L3 d^6)
        (by positivity)) ?_
      rw [← pow_add]
      exact pow_le_pow_right₀ he (by decide)
    unfold tau
    rw [← pow_mul]
    field_simp
    linarith only [hh']
  have h₄ : 2 * (1/L3 d^30) ≤ 1/L3 d^18 := by
    field_simp
    exact ht.trans (le_self_pow₀ he (by decide))
  exact ⟨limits ht,by rw [tau,div_le_one (by positivity)]; exact one_le_pow₀ he,hv,hl,by linarith only [h₁,h₂,show 0 ≤ 1/L3 d^30 by positivity],
    by linarith only [h₁,h₂,h₃,h₄]⟩

end LinearArboricity.Cut.Draw

/-!
A single local statement packages the token counts before and after the
payments, the random port marks, and the additional ports in (M3).
-/

namespace LinearArboricity.Cut.Draw

open Body Scale

variable {V A U X : Type*} [Fintype V] [Fintype A]
    {J : SimpleGraph V} {B : Finset V} {d : ℕ} {t h : ℝ} {M : B → ℕ}
    {T : B → Finset U} {W : B → A → ℝ} {a : ∀ v ∈ B, 0 < share d J v}
    {R : B → Finset X} {f : X → Bool} {S : A → Finset B}

def Raw (J : SimpleGraph V) (d : ℕ) (t : ℝ) {B : Finset V} (M : B → ℕ)
    (a : ∀ v ∈ B, 0 < share d J v) (W : B → A → ℝ) :=
  Tested W (L3 d^9) t (testRange J d t) (grouped (panel B (share d J) a) univ)
    (fun v ↦ (M v : ℝ)/2) (L3 d^9-2) (1/L3 d^30/2) ∧
  Columns W (fun v ↦ (M v : ℝ)/2) (1/L3 d^18/4)

structure Marked (M : B → ℕ) (R : B → Finset X) (T : B → Finset U) (f : X → Bool)
    (S : A → Finset B) (d : ℕ) (t h : ℝ) : Prop where
  tokens : Cells R
  ports : Cells T
  cancelled : ∀ v, (R v).card ≤ M v
  cost : ∀ u, ∑ v ∈ S u, ((M v : ℝ) - (R v).card) ≤ t / L4 d
  retained : ∀ v, mark R f v ≤ (T v).card
  extras : ∀ u, ∑ v ∈ S u, (((T v).card : ℝ) - mark R f v) ≤ 16*t/h

omit [Fintype V] in
lemma Marked.remove (m : Marked M R T f S d t h)
    (w : Bounds W (L3 d^9) t) (hw : ∀ u v, W v u ≠ 0 → v ∈ S u) :
    Correction W (fun v ↦ (M v : ℝ)/2) (fun v ↦ ((R v).card : ℝ)/2) (L3 d^9/(2*L4 d)) := by
  have ht := w.time
  rw [show L3 d^9/(2*L4 d) = t/L4 d/2*(L3 d^9/t) by field_simp]
  refine w.edit_neighbors S hw (fun u ↦ ?_)
  refine le_trans ?_ (div_le_div_of_nonneg_right (m.cost u) (by norm_num : (0:ℝ) ≤ 2))
  rw [Body.sum_div]
  refine sum_le_sum fun v _ ↦ ?_
  have he := (Nat.cast_le (α := ℝ)).mpr (m.cancelled v)
  rw [abs_of_nonpos (by linarith only [he])]
  exact le_of_eq (by ring)

omit [Fintype V] in
lemma Marked.add (m : Marked M R T f S d t h) (sc : MarkScale d h)
    (w : Bounds W (L3 d^9) t) (hw : ∀ u v, W v u ≠ 0 → v ∈ S u) :
    Correction W (fun v ↦ mark R f v/(2*tau d)) (baseMass T d) (8*L3 d^9/(tau d*h)) := by
  have ht := w.time
  have hp := sc.limits.pos
  have hh := sc.height
  rw [show 8*L3 d^9/(tau d*h) = 16*t/h/(2*tau d)*(L3 d^9/t) by field_simp; ring]
  refine w.edit_neighbors S hw (fun u ↦ ?_)
  refine le_trans ?_ (div_le_div_of_nonneg_right (m.extras u) (by positivity : 0 ≤ 2*tau d))
  rw [Body.sum_div]
  refine sum_le_sum fun v _ ↦ ?_
  rw [baseMass,← sub_div,abs_of_nonneg
    (div_nonneg (sub_nonneg.mpr (m.retained v)) (by positivity))]

theorem Raw.prepare (r : Raw J d t M a W) (m : Marked M R T f S d t h) (sc : MarkScale d h)
    (w : Bounds W (L3 d^9) t) (hw : ∀ u v, W v u ≠ 0 → v ∈ S u)
    (hf : Passed R W (L3 d^9) t (tau d) (2*tau d) (testRange J d t) f) :
    Prepared J d t T a W := by
  have hp := sc.limits.pos
  have ht := sc.low
  have he : 2/(2*tau d) ≤ L3 d^9 := (div_le_div_of_nonneg_left (by norm_num) hp
    (by linarith only [hp] : tau d ≤ 2*tau d)).trans sc.limits.gap
  have h₁ := m.remove w hw
  obtain ⟨ha,hb⟩ := hf.advance m.tokens hp.le ht (by positivity) he
    (r.1.edit w.nonneg h₁) (r.2.edit w.nonneg h₁)
    (fun v ↦ by field_simp)
    (c := fun v ↦ mark R f v/(2*tau d)) (fun v ↦ rfl)
  have h₂ := m.add sc w hw
  exact ⟨m.ports,(ha.edit w.nonneg h₂).weaken (by linarith) sc.cuts,
    (hb.edit w.nonneg h₂).weaken sc.degree⟩

end LinearArboricity.Cut.Draw
