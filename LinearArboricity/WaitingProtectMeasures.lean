import LinearArboricity.WaitingTransferScale

/-! A common family of interval tests for all protected measures. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Protect

open Transfer

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {K d : ℕ}
    {μ : I → V → ℝ} {M : I → ℝ} {T : Finset (Finset V)}

structure Measures (μ : I → V → ℝ) (M : I → ℝ) (K d : ℕ) : Prop where
  range : ∀ i v, 0 ≤ μ i v ∧ μ i v ≤ 1
  bound : ∀ i, ∑ v, μ i v ≤ M i
  large : ∀ i, log d ^ 12 ≤ M i
  overlap : ∀ v, (univ.filter fun i => 0 < μ i v).card ≤ d ^ K

noncomputable def points (μ : V → ℝ) := univ.filter (fun v => 0 < μ v)

structure Intervals (μ : I → V → ℝ) (d K : ℕ) (T : Finset (Finset V)) : Prop where
  size : ∀ B ∈ T, B.card = width d
  overlap : ∀ v, (T.filter fun B => v ∈ B).card ≤ d ^ K
  cover : ∀ i, ∃ P ⊆ T, Blocks (μ i) (width d) (points (μ i)) P

lemma Measures.intervals (h : Measures μ M K d) (hd : Large K d) :
    ∃ T, Intervals μ d K T := by
  have hn : 0 < width d := Nat.ceil_pos.mpr (pow_pos hd.pos _)
  have he (i) := blocks (μ := μ i) (S := points (μ i)) hn (fun v _ => (h.range i v).1)
  choose P hp using he
  let T := univ.biUnion P
  refine ⟨T, ?_, ?_, fun i => ⟨P i, fun _ hx => mem_biUnion.mpr ⟨i, mem_univ _, hx⟩, hp i⟩⟩
  · intro B hb
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hb
    exact ((hp i).size B hi).2
  · intro v
    let A := univ.filter fun i => 0 < μ i v
    let Q (i) := (P i).filter fun B => v ∈ B
    have hh (i) : (Q i).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro B hb C hc
      exact (hp i).apart B (mem_filter.mp hb).1 C (mem_filter.mp hc).1
        v (mem_filter.mp hb).2 (mem_filter.mp hc).2
    have hs : (T.filter fun B => v ∈ B) ⊆ A.biUnion Q := by
      intro B hb
      obtain ⟨hB, hv⟩ := mem_filter.mp hb
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hB
      have ha : i ∈ A := mem_filter.mpr ⟨mem_univ _,
        (mem_filter.mp (((hp i).size _ hi).1 hv)).2⟩
      exact mem_biUnion.mpr ⟨i, ha, mem_filter.mpr ⟨hi, hv⟩⟩
    refine le_trans (card_le_card hs) (card_biUnion_le.trans
      ((sum_le_sum (s := A) (fun i _ => hh i)).trans ?_))
    simpa [A] using h.overlap v

lemma Intervals.loss (h : Intervals μ d K T) (hm : Measures μ M K d) (i : I)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (X : Finset V)
    (hx : ∀ B ∈ T, ((B ∩ X).card : ℝ) ≤ a * width d) :
    ∑ v ∈ X, μ i v ≤ a * M i + width d := by
  obtain ⟨P, hp, b⟩ := h.cover i
  have he : ∑ v ∈ X, μ i v = ∑ v ∈ points (μ i) ∩ X, μ i v := by
    symm
    refine sum_subset inter_subset_right ?_
    intro v hv hn
    exact le_antisymm (not_lt.mp fun h' => hn
      (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h'⟩, hv⟩)) (hm.range i v).1
  have hh := b.bound 1 zero_le_one (fun v _ => (hm.range i v).2) a ha ha' X
    (fun B hB => hx B (hp hB))
  have hs : ∑ v ∈ points (μ i), μ i v ≤ M i :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ =>
      (hm.range i v).1).trans (hm.bound i)
  rw [he]
  linarith only [hh, mul_le_mul_of_nonneg_left hs ha]

lemma Intervals.transfer (h : Intervals μ d K T) (hm : Measures μ M K d) (hd : Large K d)
    (i : I) (X : Finset V)
    (hx : ∀ B ∈ T, ((B ∩ X).card : ℝ) ≤ (width d : ℝ) / log d ^ 3) :
    ∑ v ∈ X, μ i v ≤ 2 / log d ^ 3 * M i := by
  have hh : 1 ≤ log d := by linarith only [hd.log]
  have hp := hd.pos
  have ha : 1 / log d ^ 3 ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ hh
  have hu := h.loss hm i (by positivity) ha X
    (fun B hb => by rw [one_div, inv_mul_eq_div]; exact hx B hb)
  have hw : (width d : ℝ) ≤ M i / log d ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    have hc : (width d : ℝ) ≤ 2 * log d ^ 6 := by
      unfold width
      linarith only [Nat.ceil_lt_add_one (pow_nonneg hp.le 6), one_le_pow₀ (n := 6) hh]
    have he : 2 ≤ log d ^ 3 := by
      linarith only [hd.log, pow_le_pow_right₀ hh (show 1 ≤ 3 by decide)]
    linarith only [mul_le_mul_of_nonneg_right hc (pow_nonneg hp.le 3),
      mul_le_mul_of_nonneg_right he (pow_nonneg hp.le 9), hm.large i]
  simp only [div_eq_mul_inv] at hu hw ⊢
  linarith only [hu, hw]

end LinearArboricity.Protect
