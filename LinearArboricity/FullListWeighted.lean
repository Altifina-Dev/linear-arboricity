import LinearArboricity.CutTransferRankOutput

/-! The codegree-two form of Lemma 6.1. The proof of StageRanks.Data.thin
uses only weighted degrees, control sets and the degree bounds. We apply
the same estimate to triples in which two labels may use the same pair. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Nibble Sampling LocalLemma Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {V I : Type u} [Fintype V] [Fintype I] {n : ℕ}
    {A T : Fin n → SimpleGraph V} {w : Link V n → ℝ} {C : I → Finset (Point V n)}
    {m : I → ℝ} {h μ : ℝ}

/-- The triples are the pairs (j,e) with e in A j. The points are labels
and path ends. Every constraint on weights is restricted to actual triples. -/
structure Weighted (A : Fin n → SimpleGraph V) (w : Link V n → ℝ)
    (C : I → Finset (Point V n)) (m : I → ℝ) (h μ : ℝ) : Prop where
  codegree : ∀ x y, x ≠ y →
    ((triples A).filter fun e ↦ x ∈ vertices e ∧ y ∈ vertices e).card ≤ 2
  weights : ∀ e ∈ triples A, 0 ≤ w e ∧ w e ≤ 1
  upper : ∀ x, ∑ e ∈ star A x, w e ≤ μ + μ/h^8
  lower : ∀ i, ∀ x ∈ C i, μ - μ/h^8 ≤ ∑ e ∈ star A x, w e
  scale : ∀ i, μ ≤ m i
  controls : ∀ i, ((C i).card : ℝ) ≤ 10 * m i
  degree : ∀ x, ((star A x).card : ℝ) ≤ exp h
  occurs : ∀ x, ((univ.filter fun i ↦ x ∈ C i).card : ℝ) ≤ exp h
  size : ∀ i, ((C i).card : ℝ) ≤ exp h

lemma Weighted.pairs (a : Weighted A w C m h μ) (ht : ∀ j, T j ≤ A j)
    (x y : Point V n) (hxy : x ≠ y) :
    ((triples T).filter fun e ↦ x ∈ vertices e ∧ y ∈ vertices e).card ≤ 2 := by
  refine le_trans (card_le_card ?_) (a.codegree x y hxy)
  intro e he
  obtain ⟨he,hx,hy⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_triples.mpr (edgeSet_mono (ht e.1) (mem_triples.mp he)),hx,hy⟩

lemma Weighted.label_bound (a : Weighted A w C m h μ) (ht : ∀ j, T j ≤ A j)
    (j : Fin n) (x : V) : (T j).degree x ≤ 2 := by
  have he := label_incidence T j (fun e ↦ x ∈ e)
  rw [← incidenceFinset_eq_filter,card_incidenceFinset_eq_degree] at he
  rw [← he]
  exact le_trans (card_le_card (fun e h ↦ mem_filter.mpr
    ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1,path_mem.mpr (mem_filter.mp h).2.2⟩))
    (a.pairs ht (.inl j) (.inr x) (by simp))

theorem Weighted.thin' (a : Weighted A w C m h μ) (hs : ∀ e, 0 ≤ w e ∧ w e ≤ 1) (hh : 100 ≤ h) (hm : h^50 ≤ μ) :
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
    (fun e ↦ coin_pos (hs e).1 (hs e).2) (fun _ ↦ coin_sum _) hw
    hh f (star A) (fun _ ↦ 1) (fun _ ↦ t) (fun _ ↦ μ / h^8) hr
    (fun x ↦ count_changes (star A x)) hrow hcol (fun _ ↦ ht) hu
  have hd (x) : |(deg vertices (triples (chosen A z)) x : ℝ) -
      ∑ e ∈ star A x, w e| ≤ μ / h^8 := by
    rw [star_chosen,← count_bits w]
    exact hz x
  refine ⟨chosen A z,chosen_le A z,fun x ↦ ?_,fun i x hx ↦ ?_⟩
  · linarith only [(abs_le.mp (hd x)).2,a.upper x]
  · linarith only [(abs_le.mp (hd x)).1,a.lower i x hx]


theorem Weighted.thin (a : Weighted A w C m h μ) (hh : 100 ≤ h) (hm : h^50 ≤ μ) :
    ∃ T, Sparse A T C h μ := by
  let w' := fun e ↦ if e ∈ triples A then w e else 0
  have hs (e) : 0 ≤ w' e ∧ w' e ≤ 1 := by
    unfold w'
    split
    · exact a.weights _ ‹_›
    · norm_num
  have he (x) : ∑ e ∈ star A x, w' e = ∑ e ∈ star A x, w e :=
    sum_congr rfl fun e h ↦ if_pos (mem_filter.mp h).1
  have hw : Weighted A w' C m h μ :=
    ⟨a.codegree,fun e _ ↦ hs e,fun x ↦ (he x).trans_le (a.upper x),
      fun i x hx ↦ (a.lower i x hx).trans_eq (he x).symm,a.scale,a.controls,
      a.degree,a.occurs,a.size⟩
  exact hw.thin' hs hh hm

end LinearArboricity.Cycles.StageRanks
