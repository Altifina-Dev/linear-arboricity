import LinearArboricity.FullOrderedBlocks
import LinearArboricity.WaitingProtectMeasures

/-! A common family of interval tests, retaining the ordered
partition of precisely the positive support of every measure. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Protect

open Transfer

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {K d : ℕ}
    {μ : I → V → ℝ} {M : I → ℝ} {T : Finset (Finset V)}

structure OrderedIntervals (μ : I → V → ℝ) (d K : ℕ) (T : Finset (Finset V)) : Prop where
  size : ∀ B ∈ T, B.card = width d
  overlap : ∀ v, (T.filter fun B => v ∈ B).card ≤ d ^ K
  cover : ∀ i, ∃ P ⊆ T, OrderedBlocks (μ i) (width d) (points (μ i)) P

omit [Fintype I] in
theorem OrderedIntervals.toIntervals (h : OrderedIntervals μ d K T) :
    Intervals μ d K T := by
  refine ⟨h.size,h.overlap,fun i => ?_⟩
  obtain ⟨P,hP,hb⟩ := h.cover i
  exact ⟨P,hP,hb.toBlocks⟩

theorem Measures.ordered (h : Measures μ M K d) (hd : Large K d) :
    ∃ T, OrderedIntervals μ d K T := by
  have hn : 0 < width d := Nat.ceil_pos.mpr (pow_pos hd.pos _)
  have he (i) := ordered_blocks (μ := μ i) (S := points (μ i)) hn (fun v _ => (h.range i v).1)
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

end LinearArboricity.Protect
