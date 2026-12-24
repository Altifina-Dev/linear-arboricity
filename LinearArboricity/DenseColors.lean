import LinearArboricity.DenseDrop

/-! Reduction from q colors to precisely 11m colors in v44 §5.1. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense

universe u

variable {V : Type u} [Fintype V] {H : SimpleGraph V} {q m : ℕ} {U : Finset V}
  {T I : Fin q → Finset V} {p : Fin q → V → V} {β : ℝ}

lemma Valid.take_color (hv : Valid H U T I p) {c : Fin q} (ht : (T c).card = 2)
    (hm : 0 < m) (hn : 22 * m ≤ U.card) (hi : (T c ∪ I c).card ≤ m)
    (hd : ∀ v ∈ U, U.card ≤ H.degree v + m) :
    ∃ P : SimpleGraph V, IsLinearForest P ∧ P ≤ H ∧
      (∀ v ∈ U, P.degree v + weight (T c) (I c) v = 2) ∧
      ∀ v ∈ T c, P.Reachable v (p c v) := by
  obtain ⟨x, hx⟩ := hv.nonempty c
  obtain ⟨hy, hne, hpx⟩ := hv.pairs c x hx
  have he : T c = {x, p c x} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
      (ht.trans_le (card_pair hne.symm).ge)
  let W := U \ I c
  have hw : 5 * m < W.card := by
    have hc := card_sdiff_add_card_eq_card (hv.isolates c)
    have hci := (card_le_card (subset_union_right (s₁ := T c) (s₂ := I c))).trans hi
    unfold W
    omega
  have hmiss : ∀ v ∈ W, (W \ H.neighborFinset v).card ≤ m := by
    intro v hv'
    have hsub : H.neighborFinset v ⊆ U :=
      fun w hw' => hv.confined ((H.mem_neighborFinset v w).mp hw').symm
    have hc := card_sdiff_add_card_eq_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
    have hd' := hd v (mem_sdiff.mp hv').1
    have hs : W \ H.neighborFinset v ⊆ U \ H.neighborFinset v := by
      intro a ha
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp ha).1).1, (mem_sdiff.mp ha).2⟩
    exact (card_le_card hs).trans (by omega)
  have htW : T c ⊆ W := fun _ h =>
    mem_sdiff.mpr ⟨hv.terms c h, disjoint_left.mp (hv.disjoint c) h⟩
  obtain ⟨P, hp, hle, hr, hdeg⟩ := spanning_path hw hmiss (htW hx) (htW hy) hne.symm
  refine ⟨P, hp, hle, ?_, ?_⟩
  · intro v hU
    rw [hdeg, weight]
    by_cases hI : v ∈ I c
    · have hnot := disjoint_right.mp (hv.disjoint c) hI
      simp [W, hI, hnot]
    · simp only [W, mem_sdiff, hU, hI, not_false_eq_true, and_self, if_true, if_false, he,
        mem_insert, mem_singleton]
      split <;> decide
  · intro v hv'
    rw [he, mem_insert, mem_singleton] at hv'
    rcases hv' with rfl | rfl
    · exact hr
    · rw [hpx]
      exact hr.symm

/-- Conditions preserved when taking colors out. -/
structure Room (U : Finset V) (T I : Fin q → Finset V) (m : ℕ) (β : ℝ) : Prop where
  positive : 0 < m
  fits : 22 * m ≤ U.card
  excess : (U.card : ℝ) ≤ (22 + β) * m
  small : 3 * β ≤ 1
  terms : ∀ i, (T i).card = 2
  supports : ∀ i, ((T i ∪ I i).card : ℝ) ≤ β * m
  light : ∀ v ∈ U, (load T I v : ℝ) ≤ β * m

lemma Valid.remaining_degree (hv : Valid H U T I p) (hr : Room U T I m β)
    (hq : 11 * m ≤ q) {v : V} (hx : v ∈ U) :
    (U.card : ℝ) ≤ H.degree v + 3 * β * (m : ℝ) := by
  have hw : 2 * (q : ℝ) ≤ H.degree v + 2 * (load T I v : ℝ) := by
    exact_mod_cast (hv.wheel v hx).symm.trans_le
      (Nat.add_le_add_left (weight_bounds hv.disjoint v).2 (H.degree v))
  have hq' : 11 * (m : ℝ) ≤ q := by exact_mod_cast hq
  linarith only [hr.excess, hr.light v hx, hw, hq']

omit [Fintype V] in
lemma Room.drop {T I : Fin (q + 1) → Finset V} (hr : Room U T I m β) :
    Room U (initial T) (initial I) m β := by
  refine ⟨hr.positive, hr.fits, hr.excess, hr.small, fun i => hr.terms i.castSucc,
    fun i => hr.supports i.castSucc, ?_⟩
  intro v hv
  have hle : load (initial T) (initial I) v ≤ load T I v := by
    unfold load
    rw [Fin.sum_univ_castSucc]
    exact Nat.le_add_right _ _
  exact (Nat.cast_le.mpr hle).trans (hr.light v hv)

theorem remove_colors (hv : Valid H U T I p) (hr : Room U T I m β) (hq : 11 * m ≤ q)
    (done : ∀ (k : ℕ) (J : SimpleGraph V) (A B : Fin k → Finset V) (r : Fin k → V → V),
      k = 11 * m → Valid J U A B r → Room U A B m β → Solved J A B U r) :
    Solved H T I U p := by
  induction q generalizing H with
  | zero =>
    have := hr.positive
    omega
  | succ q ih =>
    by_cases he : q + 1 = 11 * m
    · exact done _ _ _ _ _ he hv hr
    have hs : ((T (Fin.last q) ∪ I (Fin.last q)).card : ℝ) ≤ m := by
      exact (hr.supports _).trans (mul_le_of_le_one_left (Nat.cast_nonneg _)
        (by linarith only [hr.small]))
    have hd : ∀ v ∈ U, U.card ≤ H.degree v + m := by
      intro v hx
      have hh := hv.remaining_degree hr hq hx
      have he' : (U.card : ℝ) ≤ H.degree v + (m : ℝ) := hh.trans (add_le_add le_rfl
        (mul_le_of_le_one_left (Nat.cast_nonneg _) hr.small))
      exact_mod_cast he'
    obtain ⟨P, hp, hle, hdeg, hreach⟩ :=
      hv.take_color (hr.terms (Fin.last q)) hr.positive hr.fits (by exact_mod_cast hs) hd
    exact restore_color hp hle hdeg hreach (ih (hv.remove hle hdeg) hr.drop (by omega))

end LinearArboricity.Dense
