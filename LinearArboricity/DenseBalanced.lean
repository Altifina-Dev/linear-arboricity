import LinearArboricity.DenseMark

/-! Claim on sparse marks in v44 §5.2. The constant 212 accounts for
53 tests with at most 4μm failures on each line. The proof uses a
fourth-moment bound and no analytic probability estimates. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

abbrev Query (n : ℕ) :=
  (Batch × Line n × Test) ⊕ (Batch × Batch × Layer × Bool × Bool)

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n]
  {H : SimpleGraph V} {F : Fin q → SimpleGraph V}
  {T I : Fin q → Finset V} {p : Fin q → V → V} {μ : ℝ} {f : Frame U q n}

lemma query_size (hw : m = 2 * n) :
    Fintype.card (Query n) = 1749 * m + 10648 := by
  simp [Query, Batch, Line, Layer, hw]
  omega

lemma query_margin (hw : m = 2 * n) (hlarge : 4000000 < μ ^ 4 * m) :
    (Fintype.card (Query n) : ℝ) * (256 * (m : ℝ) ^ 2) < (μ * m) ^ 4 := by
  have hn := NeZero.ne n
  have hm : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  rw [query_size hw]
  push_cast
  have hz : (0 : ℝ) < m := by linarith only [hm]
  have hs : (1749 * (m : ℝ) + 10648) * 256 < 4000000 * m := by linarith only [hm]
  linarith only [mul_lt_mul_of_pos_right hs (by positivity : 0 < (m : ℝ) ^ 2),
    mul_lt_mul_of_pos_right hlarge (by positivity : 0 < (m : ℝ) ^ 3)]

noncomputable def response (H : SimpleGraph V) (f : Frame U q n)
    (T I : Fin q → Finset V) (F : Fin q → SimpleGraph V) :
    Query n → Placement n → ℝ
  | .inl (j, l, t) => hits (sampling l t) (faulty H f T I F j l t)
  | .inr (j, j', k, d, d') => if j' = j then fun _ => 0 else overlap j j' k d d'

noncomputable def budget (m : ℕ) (μ : ℝ) : Query n → ℝ
  | .inl _ => 3 * μ * m
  | .inr _ => m / 4

lemma Prepared.query (hp : Prepared H U T I p m n μ f F) (hm : MarkScale m μ) (r : Query n) :
    Fourth (response H f T I F r) (budget m μ r) m := by
  rcases r with ⟨j, l, t⟩ | ⟨j, j', k, d, d'⟩
  · exact hp.test hm j l t
  · rw [response, budget]
    split
    · exact Fourth.bound (fun _ => by positivity)
    · exact test_halves hp.width ‹_› k d d'

noncomputable def initialMarks (H : SimpleGraph V) (f : Frame U q n)
    (T I : Fin q → Finset V) (F : Fin q → SimpleGraph V) (ω : Placement n)
    (j : Batch) (l : Line n) : Finset (Label n) :=
  univ.filter fun a => ¬ Clean H f T I F ω j (shade l a) (axis false l a)

lemma marks_le (ω : Placement n) (j : Batch) (l : Line n)
    (h : ∀ t, hits (sampling l t) (faulty H f T I F j l t) ω ≤ 3 * μ * m + μ * m) :
    ((initialMarks H f T I F ω j l).card : ℝ) ≤ 212 * μ * m := by
  let B := fun t => (sampling l t).filter (faulty H f T I F j l t ω)
  have he (t) : ((B t).card : ℝ) ≤ 3 * μ * m + μ * m := by
    have hh := h t
    rw [hits_eq] at hh
    exact hh
  have hs : initialMarks H f T I F ω j l ⊆ univ.biUnion B := by
    intro a ha
    by_contra hn
    refine (mem_filter.mp ha).2 (clean_of_no_fault ω j l a ?_)
    exact fun t ht hbad => hn (mem_biUnion.mpr ⟨t, mem_univ _, mem_filter.mpr ⟨ht, hbad⟩⟩)
  have hb : (initialMarks H f T I F ω j l).card ≤ ∑ t, (B t).card :=
    (card_le_card hs).trans card_biUnion_le
  calc
    _ ≤ ∑ t, ((B t).card : ℝ) := by exact_mod_cast hb
    _ ≤ ∑ _ : Test, (3 * μ * m + μ * m) := sum_le_sum (fun t _ => he t)
    _ = _ := by rw [sum_const, card_univ, test_size, nsmul_eq_mul]; push_cast; ring

structure Balanced (H : SimpleGraph V) (f : Frame U q n) (T I : Fin q → Finset V)
    (F : Fin q → SimpleGraph V) (m : ℕ) (μ : ℝ) (ω : Placement n) : Prop where
  sparse : ∀ j l, ((initialMarks H f T I F ω j l).card : ℝ) ≤ 212 * μ * m
  overlap : ∀ j j', j ≠ j' → ∀ k d d',
    (m : ℝ) / 5 ≤ (f.halfSet ω j k d ∩ f.halfSet ω j' k d').card

theorem Prepared.balanced (hp : Prepared H U T I p m n μ f F) (hm : MarkScale m μ)
    (hlarge : 4000000 < μ ^ 4 * m) :
    ∃ ω, Balanced H f T I F m μ ω := by
  obtain ⟨ω, hω⟩ := Fourth.choose (hp.query hm) (by linarith only [hm.wide] : 0 ≤ μ * m)
    (query_margin hp.width hlarge)
  refine ⟨ω, fun j l => marks_le ω j l (fun t => hω (.inl (j, l, t))), ?_⟩
  intro j j' hj k d d'
  rw [f.overlap_card]
  have hu := hω (.inr (j, j', k, d, !d'))
  rw [response, if_neg hj.symm, budget] at hu
  have hw : (m : ℝ) = 2 * n := by exact_mod_cast hp.width
  linarith only [hu, hw, overlap_add j j' k d d' ω,
    mul_le_mul_of_nonneg_right hm.small (Nat.cast_nonneg m)]

end LinearArboricity.Dense.Template
