import LinearArboricity.ChoiceWeights
import LinearArboricity.ChoiceConcentrate

/-! Removing the triple weights in §6.2 by independent sampling. -/

open scoped Classical
open Finset SimpleGraph Real

namespace LinearArboricity.Cycles

open Nibble Sampling LocalLemma

attribute [local instance 2500] pointDec

universe u

variable {V I : Type u} [Fintype V] [Fintype I] {n : ℕ} {M : SimpleGraph V}
    {A : Fin n → SimpleGraph V} {w : Fin n → ℝ} {C : I → Finset (Fin n)} {m : I → ℝ}
    {h μ : ℝ}

structure Thinned (A T : Fin n → SimpleGraph V) (h μ : ℝ) : Prop where
  subset : ∀ j, T j ≤ A j
  labels_low : ∀ j, μ - μ / h^8 ≤ ((T j).edgeFinset.card : ℝ)
  labels_high : ∀ j, ((T j).edgeFinset.card : ℝ) ≤ μ + μ / h^8
  ends : ∀ x, ((∑ j, (T j).degree x : ℕ) : ℝ) ≤ μ + μ / h^8

private theorem thin_estimate (hh : 100 ≤ h) (hm : h^50 ≤ μ) :
    h^2 + (1 / (2 * h^8))^2 * μ ≤ 1 / (2 * h^8) * (μ / h^8) := by
  have hp : 0 < h := by linarith
  have h₁ : 1 ≤ h := by linarith
  have hl : h^19 ≤ μ := (pow_le_pow_right₀ h₁ (by decide : 19 ≤ 50)).trans hm
  field_simp
  linarith only [hl, mul_le_mul_of_nonneg_right (by linarith : 4 ≤ h) (pow_nonneg hp.le 18)]

private theorem draw_rows {J K : Type*} [Fintype J] [Fintype K]
    (q : J → ℝ) (read : K → Finset J) (hw' : ∀ j, 0 ≤ q j ∧ q j ≤ 1)
    (hh : 100 ≤ h) (hm : h^50 ≤ μ)
    (hrow : ∀ x, ((read x).card : ℝ) ≤ exp (10*h))
    (hcol : ∀ e, ((univ.filter fun x ↦ e ∈ read x).card : ℝ) ≤ exp (10*h))
    (hvals : ∀ x, ∑ e ∈ read x, q e ≤ μ) :
    ∃ z : J → Bool, ∀ x, |(((read x).filter fun e ↦ z e).card : ℝ) -
      ∑ e ∈ read x, q e| ≤ μ / h^8 := by
  let p (e : J) := coin (q e)
  let f (x : K) (z : J → Bool) := (((read x).filter fun e ↦ z e).card : ℝ)
  let t := 1 / (2 * h^8)
  have hp : 0 < h := by linarith
  have h₁ : 1 ≤ h := by linarith
  have hw (e : J) : mean (p e) (fun b ↦ @ite ℝ (b = false)
      (Classical.propDecidable _) 0 1) ≤ q e := by
    have he : (fun b : Bool ↦ @ite ℝ (b = false) (Classical.propDecidable _) 0 1) =
        (fun b : Bool ↦ if b = false then (0 : ℝ) else 1) := by
      funext b
      cases b <;> simp
    rw [he]
    exact (coin_baseline _).le
  have hr (x : K) : Reads (f x) (read x) := by
    intro z z' hz
    unfold f
    have he : (read x).filter (fun e ↦ z e) = (read x).filter (fun e ↦ z' e) :=
      filter_congr (fun e he ↦ by rw [hz e he])
    rw [he]
  have ht : 0 ≤ t ∧ t * 1 ≤ 1 := by
    unfold t
    rw [mul_one, div_le_one (by positivity)]
    exact ⟨by positivity, by linarith [one_le_pow₀ h₁ (n := 8)]⟩
  have hu (x : K) : h^2 + t^2 * ((∑ e ∈ read x, q e) * (1 : ℝ)^2) ≤
      t * (μ / h^8) := by
    rw [one_pow, mul_one]
    exact le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hvals x) (sq_nonneg _)))
      (thin_estimate hh hm)
  obtain ⟨z, hz⟩ := concentrate (a := fun _ ↦ false) (p := p) (q := q)
    (fun e ↦ coin_pos (hw' e).1 (hw' e).2) (fun _ ↦ coin_sum _) hw
    hh f read (fun _ ↦ 1) (fun _ ↦ t) (fun _ ↦ μ / h^8) hr
    (fun x ↦ count_changes (read x)) hrow hcol (fun _ ↦ ht) hu
  refine ⟨z, fun x ↦ ?_⟩
  rw [← count_bits q]
  exact hz x

theorem RankData.thin (a : RankData M A w C m h μ) (hh : 100 ≤ h) (hm : h^50 ≤ μ) :
    ∃ T, Thinned A T h μ := by
  have hrow (x : Point V n) : ((star A x).card : ℝ) ≤ exp (10*h) := by
    refine le_trans ?_ (exp_le_exp.mpr (by linarith : h ≤ 10*h))
    change (deg vertices (triples A) x : ℝ) ≤ _
    cases x with
    | inl j => rw [label_degree]; exact a.lists j
    | inr z => rw [path_degree]; exact a.degree z
  letI : DecidableEq (Link V n) := fun _ _ ↦ Classical.propDecidable _
  have hcol (e : Link V n) :
      ((univ.filter fun x ↦ e ∈ star A x).card : ℝ) ≤ exp (10*h) := by
    have he : ((univ.filter fun x ↦ e ∈ star A x).card : ℝ) ≤ 3 := by
      have he' : (univ.filter fun x ↦ e ∈ star A x).card ≤ 3 := by
        by_cases he : e ∈ triples A
        · refine le_trans (card_le_card ?_) (triple_card _ he).le
          intro x hx
          exact (mem_filter.mp (mem_filter.mp hx).2).2
        · simp [Nibble.star, he]
      exact_mod_cast he'
    linarith [Real.add_one_le_exp (10*h)]
  have hu (x : Point V n) : ∑ e ∈ star A x, w e.1 ≤ μ := by
    cases x with
    | inl j => rw [label_weight, a.labels]
    | inr z => rw [path_weight]; exact a.paths z
  obtain ⟨z, hz⟩ := draw_rows (fun e : Link V n ↦ w e.1) (star A)
    (fun e ↦ a.weights e.1) hh hm hrow hcol hu
  have hd (x) : |(deg vertices (triples (chosen A z)) x : ℝ) -
      ∑ e ∈ star A x, w e.1| ≤ μ / h^8 := by
    rw [star_chosen]
    exact hz x
  have hl (j) := hd (Sum.inl j)
  simp only [label_degree, label_weight, a.labels] at hl
  refine ⟨chosen A z, chosen_le A z, ?_, ?_, ?_⟩
  · intro j
    linarith only [(abs_le.mp (hl j)).1]
  · intro j
    linarith only [(abs_le.mp (hl j)).2]
  · intro x
    have he := hd (Sum.inr x)
    rw [path_degree, path_weight] at he
    linarith only [(abs_le.mp he).2, a.paths x]

end LinearArboricity.Cycles
