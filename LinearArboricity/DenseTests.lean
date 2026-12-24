import LinearArboricity.DensePlacement

/-! Fourth moments for special pairs, missing step edges and missing
edges of the end matchings. A fixed point is counted separately. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n]
  {H : SimpleGraph V} {F : Fin q → SimpleGraph V}
  {T I : Fin q → Finset V} {p : Fin q → V → V} {μ : ℝ} {f : Frame U q n}

/-- Sufficient density and width for the marking estimates. -/
structure MarkScale (m : ℕ) (μ : ℝ) : Prop where
  small : μ ≤ 1 / 20
  wide : 1 ≤ μ * m

lemma MarkScale.cap (h : MarkScale m μ) : 3 * μ * m ≤ (m : ℝ) := by
  linarith only [mul_le_mul_of_nonneg_right h.small (Nat.cast_nonneg m), Nat.cast_nonneg (α := ℝ) m]

lemma hits_eq {α β : Type*} (A : Finset β) (R : α → β → Prop) (ω : α)
    [d : DecidablePred (R ω)] : hits A R ω = ((A.filter (R ω)).card : ℝ) := by
  have he : d = fun b => Classical.propDecidable (R ω b) := Subsingleton.elim _ _
  rw [he]
  rfl

lemma Prepared.test_special (hp : Prepared H U T I p m n μ f F) (hm : MarkScale m μ)
    (j : Batch) (l : Line n) (k : Layer) (x : Label n → Label n)
    (hx : l.1 = none → Function.Injective x) :
    Fourth (hits univ (fun ω a => f.vertex ω j k (x a) ∈
      special U (U \ f.layers) T I F (f.paint ω j (shade l a))))
      (3 * μ * m) m := by
  by_cases h : l.1 = none
  · apply Fourth.bound
    intro ω
    simp only [shade, if_pos h]
    rw [hits_eq]
    exact hp.rare_vertex ω j k (f.paint ω j l.2) (hx h)
  let R := fun (ω : Placement n) (a z : Label n) => f.vertex ω j k (x a) ∈
    special U (U \ f.layers) T I F (f.tone j z)
  have he : Fintype.card (Label n) = m := label_card.trans hp.width.symm
  have hh : Set.InjOn (shade l) (univ : Finset (Label n)) := by
    intro a _ b _ hab
    simpa [shade, h] using hab
  have hh' := unary (j, none) R hh (D := 2 * μ * m)
    (by
      intro ω i j' a z
      simp only [R, Frame.vertex, exchange_other (by simp :
        (j, some k) ≠ ((j, none) : Slot))])
    (by
      intro ω a _
      unfold R
      rw [filter_congr_decidable]
      exact hp.rare_color j (f.vertex_mem ω j k (x a)))
    (b := 3 * μ * m) (by
      rw [card_univ]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      linarith only [hm.wide])
    (by rw [he]; exact hm.cap)
  rw [he] at hh'
  exact hh'

lemma Prepared.test_cross (hp : Prepared H U T I p m n μ f F) (hm : MarkScale m μ)
    (j : Batch) {k k' : Layer} (hk : k ≠ k') {x : Label n → Label n}
    (hx : Function.Injective x) (y : Label n → Label n) :
    Fourth (hits univ (fun ω a =>
      ¬ H.Adj (f.vertex ω j k (x a)) (f.vertex ω j k' (y a)))) (3 * μ * m) m := by
  let R := fun (ω : Placement n) (a z : Label n) =>
    ¬ H.Adj (f.place k z) (f.vertex ω j k' (y a))
  have he : Fintype.card (Label n) = m := label_card.trans hp.width.symm
  have hh := unary (j, some k) R (A := univ) hx.injOn (D := μ * m)
    (by
      intro ω i j' a z
      simp only [R, Frame.vertex, exchange_other (by simp [hk.symm] :
        (j, some k') ≠ ((j, some k) : Slot))])
    (by
      intro ω a _
      unfold R
      rw [filter_congr_decidable]
      exact hp.absences k (f.vertex_mem ω j k' (y a)))
    (b := 3 * μ * m) (by
      rw [card_univ]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      linarith only [hm.wide])
    (by rw [he]; exact hm.cap)
  rw [he] at hh
  exact hh

lemma Prepared.test_step (hp : Prepared H U T I p m n μ f F) (hm : MarkScale m μ)
    (j : Batch) (l : Line n) {k k' : Layer} (hk : k ≠ k') (d : Bool) :
    Fourth (hits univ (fun ω a =>
      ¬ H.Adj (f.vertex ω j k (axis d l a)) (f.vertex ω j k' (axis (!d) l a))))
      (3 * μ * m) m := by
  by_cases h : l.1 = some d
  · have hh := hp.test_cross hm j hk.symm
      (axis_inj (!d) l (by rw [h]; simp)) (axis d l)
    have he (ω : Placement n) (a : Label n) :
        (¬ H.Adj (f.vertex ω j k' (axis (!d) l a)) (f.vertex ω j k (axis d l a))) =
        (¬ H.Adj (f.vertex ω j k (axis d l a)) (f.vertex ω j k' (axis (!d) l a))) :=
      propext (not_congr (H.adj_comm _ _))
    simp_rw [he] at hh
    exact hh
  · exact hp.test_cross hm j hk (axis_inj d l h) _

noncomputable def active (d : Bool) (l : Line n) (h : Bool) : Finset (Label n) :=
  (half n h).filter fun a => axis d l a ≠ mate d l a

lemma Prepared.test_end (hp : Prepared H U T I p m n μ f F) (hm : MarkScale m μ)
    (j : Batch) (l : Line n) (k : Layer) (d h : Bool) :
    Fourth (hits (active d l h) (fun ω a =>
      ¬ H.Adj (f.vertex ω j k (mate d l a)) (f.vertex ω j k (axis d l a))))
      (3 * μ * m) m := by
  have hinj : Set.InjOn (mate d l) (active d l h) := by
    intro a ha b hb
    exact mate_half_inj hp.coprime _ _ ((half_mem.mp (mem_filter.mp ha).1).trans
      (half_mem.mp (mem_filter.mp hb).1).symm)
  by_cases hs : l.1 = some d
  · apply Fourth.bound
    intro ω
    refine le_trans ?_ (show μ * m ≤ 3 * μ * m by linarith only [hm.wide])
    refine le_trans ?_ (hp.absences k (f.vertex_mem ω j k l.2))
    rw [hits_eq]
    norm_cast
    refine card_le_card_of_injOn (fun a => ω (j, some k) (mate d l a)) ?_ ?_
    · intro a ha
      have hh := (mem_filter.mp ha).2
      rw [axis_const d l hs] at hh
      exact mem_filter.mpr ⟨mem_univ _, hh⟩
    · intro a ha b hb he
      exact hinj (mem_filter.mp ha).1 (mem_filter.mp hb).1 ((ω _).injective he)
  let R := fun (_ : Label n) (z w : Label n) => ¬ H.Adj (f.place k z) (f.place k w)
  have he : Fintype.card (Label n) = m := label_card.trans hp.width.symm
  have hh := binary (j, some k) R hinj (axis_inj d l hs).injOn (D := μ * m)
    (fun _ ha => (mem_filter.mp ha).2) (by
      intro a _ w
      unfold R
      rw [filter_congr_decidable]
      exact hp.absences k (f.place_mem k w))
    (b := 3 * μ * m) (by
      have hcard : ((active d l h).card : ℝ) ≤ Fintype.card (Label n) := by
        exact_mod_cast card_le_univ _
      exact mul_le_mul hcard (by linarith only [hm.wide]) (by linarith only [hm.wide])
        (Nat.cast_nonneg _))
    (by rw [he]; exact hm.cap)
  rw [he] at hh
  exact hh

end LinearArboricity.Dense.Template
