import LinearArboricity.FullProbMoment

/-! Uniform averages and conditioning on one more finite observation. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.FullProb

open LocalLemma Sampling

variable {Ω B : Type*} [Fintype Ω] {s : Finset Ω} {f g : Ω → ℝ} {a : ℝ}

noncomputable def onSet (s : Finset Ω) (x : Ω) : ℝ :=
  if x ∈ s then 1/(s.card:ℝ) else 0

noncomputable abbrev average (s : Finset Ω) (f : Ω → ℝ) := mean (onSet s) f

omit [Fintype Ω] in
lemma onSet_nonneg (s : Finset Ω) (x : Ω) : 0 ≤ onSet s x := by
  unfold onSet
  split <;> positivity

lemma avg_sum (s : Finset Ω) (f : Ω → ℝ) : average s f = (∑ x ∈ s, f x) / s.card := by
  unfold average mean onSet
  simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum]
  rw [one_div,inv_mul_eq_div]

lemma onSet_total (hs : s.Nonempty) : ∑ x, onSet s x = 1 := by
  have hh := avg_sum s (fun _ => 1)
  have hc : (s.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  simpa [average,mean,hc] using hh

lemma avg_le (h : ∀ x ∈ s, f x ≤ g x) : average s f ≤ average s g := by
  rw [avg_sum,avg_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

lemma avg_eq (h : ∀ x ∈ s, f x = g x) : average s f = average s g :=
  le_antisymm (avg_le fun x hx => (h x hx).le) (avg_le fun x hx => (h x hx).ge)

lemma avg_diff (hs : s.Nonempty) (h : ∀ x ∈ s, |f x - g x| ≤ a) :
    |average s f - average s g| ≤ a := by
  rw [average,average,← mean_sub,abs_le]
  exact ⟨le_trans (mean_const (onSet_total hs) _).symm.le
    (avg_le fun x hx => (abs_le.mp (h x hx)).1),le_trans
    (avg_le fun x hx => (abs_le.mp (h x hx)).2) (mean_const (onSet_total hs) _).le⟩

lemma avg_hoeffding (hs : s.Nonempty) (h : ∀ x ∈ s, ∀ y ∈ s, |f x-f y| ≤ a) :
    average s (fun x => exp (f x)) ≤ exp (average s f+a^2/8) := by
  obtain ⟨x₀,h₀⟩ := hs
  let r (x) := if x ∈ s then x else x₀
  have hr (x) : r x ∈ s := by unfold r; split <;> assumption
  have he (k : Ω → ℝ) : average s k = average s (fun x => k (r x)) :=
    avg_eq fun x hx => by simp [r,hx]
  rw [he (fun x => exp (f x)),he f]
  exact finite_hoeffding (onSet_nonneg s) (onSet_total ⟨x₀,h₀⟩)
    (fun x y => h _ (hr x) _ (hr y))

lemma avg_partition [Fintype B] (s : Finset Ω) (g : Ω → B) (f : Ω → ℝ) :
    average s (fun x => average (s.filter fun y => g y = g x) f) = average s f := by
  rw [avg_sum,avg_sum]
  congr 1
  rw [← sum_fiberwise s g,← sum_fiberwise s g f]
  refine sum_congr rfl fun b _ => ?_
  let t := s.filter fun x => g x = b
  have he : ∀ x ∈ t, average (s.filter fun y => g y = g x) f = average t f :=
    fun x hx => by rw [(mem_filter.mp hx).2]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,avg_sum]
  change (t.card:ℝ)*((∑ x ∈ t, f x)/t.card) = ∑ x ∈ t, f x
  by_cases ht : t = ∅
  · simp [ht]
  have hc : (t.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr ht)).ne'
  field_simp

end LinearArboricity.FullProb
