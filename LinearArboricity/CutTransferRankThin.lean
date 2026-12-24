import LinearArboricity.ChoiceFinal

/-!
The second use of the rank argument has controls containing both labels
and path ends. Allow an arbitrary weight on every triple. The graph at
each label records the available pairs of ends. In the stage application,
a pair of ends determines a unique label.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Nibble Sampling LocalLemma

attribute [local instance 2500] pointDec

universe u

variable {V I : Type u} [Fintype V] [Fintype I] {n : ℕ} {M : SimpleGraph V}
    {A T : Fin n → SimpleGraph V} {w : Link V n → ℝ} {C : I → Finset (Point V n)}
    {m : I → ℝ} {h μ : ℝ}

structure Data (M : SimpleGraph V) (A : Fin n → SimpleGraph V) (w : Link V n → ℝ)
    (C : I → Finset (Point V n)) (m : I → ℝ) (h μ : ℝ) : Prop where
  matching : ∀ x, M.degree x ≤ 1
  separate : Pairwise fun i j ↦ Disjoint (A i).edgeSet (A j).edgeSet
  ends : ∀ j x y, (A j).Adj x y → x ∈ M.support ∧ y ∈ M.support ∧ ¬M.Adj x y
  pair : ∀ j x, (A j).degree x ≤ 2
  weights : ∀ e, 0 ≤ w e ∧ w e ≤ 1
  upper : ∀ x, ∑ e ∈ star A x, w e ≤ μ + μ/h^8
  lower : ∀ i, ∀ x ∈ C i, μ - μ/h^8 ≤ ∑ e ∈ star A x, w e
  scale : ∀ i, μ ≤ m i
  controls : ∀ i, ((C i).card : ℝ) ≤ 10 * m i
  degree : ∀ x, ((star A x).card : ℝ) ≤ exp h
  occurs : ∀ x, ((univ.filter fun i ↦ x ∈ C i).card : ℝ) ≤ exp h
  size : ∀ i, ((C i).card : ℝ) ≤ exp h

structure Sparse (A T : Fin n → SimpleGraph V) (C : I → Finset (Point V n)) (h μ : ℝ) : Prop where
  subset : ∀ j, T j ≤ A j
  upper : ∀ x, (deg vertices (triples T) x : ℝ) ≤ μ + 2*(μ/h^8)
  lower : ∀ i, ∀ x ∈ C i, μ - 2*(μ/h^8) ≤ (deg vertices (triples T) x : ℝ)

lemma thin_estimate (hh : 100 ≤ h) (hm : h^50 ≤ μ) :
    h^2 + (1 / (4 * h^8))^2 * (μ + μ/h^8) ≤ 1 / (4 * h^8) * (μ / h^8) := by
  have hp : 0 < h := by linarith
  have h₁ : 1 ≤ h := by linarith
  have hu : 0 ≤ μ := (pow_nonneg hp.le _).trans hm
  have hl : h^19 ≤ μ := (pow_le_pow_right₀ h₁ (by decide : 19 ≤ 50)).trans hm
  have he : μ + μ/h^8 ≤ 2*μ := by linarith only [div_le_self hu (one_le_pow₀ h₁ (n := 8))]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))) ?_
  field_simp
  linarith only [hl,mul_le_mul_of_nonneg_right (by linarith : 8 ≤ h) (pow_nonneg hp.le 18)]

theorem Data.thin (a : Data M A w C m h μ) (hh : 100 ≤ h) (hm : h^50 ≤ μ) :
    ∃ T, Sparse A T C h μ := by
  let p (e : Link V n) := coin (w e)
  let f (x : Point V n) (z : Link V n → Bool) := (((star A x).filter fun e ↦ z e).card : ℝ)
  let t := 1 / (4 * h^8)
  have hp : 0 < h := by linarith
  have h₁ : 1 ≤ h := by linarith
  have hw (e : Link V n) : mean (p e) (fun b ↦ @ite ℝ (b = false)
      (Classical.propDecidable _) 0 1) ≤ w e := by
    have he : (fun b : Bool ↦ @ite ℝ (b = false) (Classical.propDecidable _) 0 1) =
        (fun b : Bool ↦ if b = false then (0 : ℝ) else 1) := by
      funext b
      cases b <;> simp
    rw [he]
    exact (coin_baseline _).le
  have hr (x : Point V n) : Reads (f x) (star A x) := by
    intro z z' hz
    unfold f
    have he : (star A x).filter (fun e ↦ z e) = (star A x).filter (fun e ↦ z' e) :=
      filter_congr (fun e he ↦ by rw [hz e he])
    rw [he]
  have ht : 0 ≤ t ∧ t * 1 ≤ 1 := by
    unfold t
    rw [mul_one,div_le_one (by positivity)]
    exact ⟨by positivity,by linarith [one_le_pow₀ h₁ (n := 8)]⟩
  have hu (x : Point V n) : h^2 + t^2 * ((∑ e ∈ star A x, w e) * (1 : ℝ)^2) ≤
      t * (μ / h^8) := by
    rw [one_pow,mul_one]
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (a.upper x) (sq_nonneg _)))
      (thin_estimate hh hm)
  have hrow (x) := (a.degree x).trans (exp_le_exp.mpr (by linarith : h ≤ 10*h))
  letI : DecidableEq (Link V n) := fun _ _ ↦ Classical.propDecidable _
  have hcol (e : Link V n) :
      ((univ.filter fun x ↦ e ∈ star A x).card : ℝ) ≤ exp (10*h) := by
    have he : ((univ.filter fun x ↦ e ∈ star A x).card : ℝ) ≤ 3 := by
      have he' : (univ.filter fun x ↦ e ∈ star A x).card ≤ 3 := by
        by_cases he : e ∈ triples A
        · refine le_trans (card_le_card ?_) (triple_card _ he).le
          intro x hx
          exact (mem_filter.mp (mem_filter.mp hx).2).2
        · simp [Nibble.star,he]
      exact_mod_cast he'
    linarith [Real.add_one_le_exp (10*h)]
  obtain ⟨z,hz⟩ := concentrate (a := fun _ ↦ false) (p := p) (q := w)
    (fun e ↦ coin_pos (a.weights e).1 (a.weights e).2) (fun _ ↦ coin_sum _) hw
    hh f (star A) (fun _ ↦ 1) (fun _ ↦ t) (fun _ ↦ μ / h^8) hr
    (fun x ↦ count_changes (star A x)) hrow hcol (fun _ ↦ ht) hu
  have hd (x) : |(deg vertices (triples (chosen A z)) x : ℝ) -
      ∑ e ∈ star A x, w e| ≤ μ / h^8 := by
    rw [star_chosen,← count_bits w]
    exact hz x
  refine ⟨chosen A z,chosen_le A z,fun x ↦ ?_,fun i x hx ↦ ?_⟩
  · linarith only [(abs_le.mp (hd x)).2,a.upper x]
  · linarith only [(abs_le.mp (hd x)).1,a.lower i x hx]

end LinearArboricity.Cycles.StageRanks
