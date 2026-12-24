import LinearArboricity.CutTestPortDraw

/-! Failure probabilities for the ports and for the orientation of outside paths. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut.Draw

open Sampling TagTest LocalLemma

variable {V U J A : Type*} [Fintype V] [Fintype U] [Fintype J] [Fintype A]
    {T : V → Finset U} {key : U → J} {pick : (J → Bool) → U → Bool} {p μ : ℝ}
    {W : V → A → ℝ} {r t σ : ℝ} {g : V → ℝ} {i : ℕ}

noncomputable def shift (T : V → Finset U) (μ σ : ℝ) (f : U → Bool) (v : V) : ℝ :=
  centered T μ f v / σ

omit [Fintype V] in
lemma Scheme.mean_shift (a : Scheme T key pick p μ) (σ : ℝ) (v : V) :
    mean (weight (fun _ : J ↦ coin p)) (fun x ↦ shift T μ σ (pick x) v) = 0 := by
  simp only [shift,div_eq_mul_inv]
  rw [mean_mul,a.mean_zero,zero_mul]

lemma Scheme.influences (a : Scheme T key pick p μ) (w : Bounds W r t)
    (hs : 18*(4/σ^2) ≤ r^9) (hg : g ∈ vectors W t i) :
    Influences r t i g (fun x ↦ shift T μ σ (pick x)) := by
  refine w.influences hg (by positivity) hs ?_
  obtain ⟨c,hc,hv⟩ := a.linear (fun v ↦ g v / σ)
  refine ⟨c,?_,hv.trans (le_of_eq ?_)⟩
  · have he (v) x : g v * shift T μ σ (pick x) v = (g v / σ) * centered T μ (pick x) v := by
      unfold shift; ring
    simp_rw [he]
    exact hc
  · simp only [div_pow, ← Body.sum_div]
    ring

theorem Scheme.cost (a : Scheme T key pick p μ) (w : Bounds W r t)
    (hs : 18*(4/σ^2) ≤ r^9) (n : ℕ) :
    (∑ i ∈ range n, ∑ g ∈ vectors W t (i+1),
      √(mean (weight (fun _ : J ↦ coin p))
        (fun x ↦ if Failed r t (i+1) g (shift T μ σ (pick x)) then 1 else 0))) ≤
      exp (-(√t/(2*r^22))) := by
  refine le_trans ?_ (w.weight_sum n)
  refine sum_le_sum fun i _ ↦ sum_le_sum fun g hg ↦ ?_
  exact Real.sqrt_le_iff.mpr ⟨(testWeight_pos _ _ _).le, test_fails w.pos
    (fun _ ↦ coin_pos a.lo a.hi) (fun _ ↦ coin_sum _) (a.mean_shift σ) (a.influences w hs hg)⟩

theorem Scheme.failure (a : Scheme T key pick p μ) (w : Bounds W r t)
    (hs : 18*(4/σ^2) ≤ r^9) (n : ℕ) :
    mean (weight (fun _ : J ↦ coin p))
      (fun x ↦ if Tests W r t n (shift T μ σ (pick x)) then 0 else 1) ≤ exp (-(√t/(2*r^22))) :=
  w.fails (fun _ ↦ coin_pos a.lo a.hi) (fun _ ↦ coin_sum _)
    (a.mean_shift σ) (fun _ _ _ _ hg ↦ a.influences w hs hg)

theorem Scheme.tail (a : Scheme T key pick p μ) {u B : ℝ} (hu : 0 ≤ u) (hb : 0 < B)
    (hg : ∑ v, g v ^ 2 ≤ B) :
    mean (weight (fun _ : J ↦ coin p))
      (fun x ↦ if u < |∑ v, g v * centered T μ (pick x) v| then 1 else 0) ≤
        2 * exp (-(u^2/(2*B))) := by
  obtain ⟨c,hc,hv⟩ := a.linear g
  have he : u^2/(2*B) + (u/B)^2/8*(∑ j, c j^2) ≤ u/B*u := by
    have hh := hv.trans (mul_le_mul_of_nonneg_left hg (by positivity))
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by positivity))) ?_
    exact le_of_eq (by field_simp; ring)
  refine hoeffding_tail (fun _ ↦ coin_pos a.lo a.hi)
    (fun _ ↦ coin_sum _) (fun x y h ↦ by rw [show x = y from funext (fun j ↦ h j (mem_univ _))])
    hc (by positivity) he _ ?_
  intro x hx
  have hz : mean (weight (fun _ : J ↦ coin p))
      (fun x ↦ ∑ v, g v * centered T μ (pick x) v) = 0 := by
    rw [mean_sum]
    exact sum_eq_zero fun _ _ ↦ by rw [mul_mean,a.mean_zero,mul_zero]
  rw [hz,sub_zero]
  exact le_of_lt hx

end LinearArboricity.Cut.Draw
