import LinearArboricity.WaitingTransferApply

/-! The separation lemma of §9.1.4 for any already fixed choice
of intervals. It suffices that, within each measure, the intervals
are disjoint subsets of its positive support. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Transfer

universe u

variable {V : Type u} [Fintype V] {I J : Type*} [Fintype I] [Fintype J]
    {G M : SimpleGraph V} {d : ℕ} {P : Finset (Sym2 V)}
    {ψ : I → ↥P → ℝ} {μ : J → V → ℝ} {T : J → Finset (Finset V)} {K : ℝ}

theorem separation (hd : Large ⌈K⌉₊ d) (h : Eligible G M P d)
    (hw : ∀ i e, 0 ≤ ψ i e ∧ ψ i e ≤ 1 / (d : ℝ)^(10*r0))
    (hm : ∀ i, 1/10 ≤ ∑ e, ψ i e ∧ ∑ e, ψ i e ≤ 1)
    (hr : ∀ i, ((univ.filter fun e => 0 < ψ i e).card : ℝ) ≤ limit d)
    (hc : ∀ e, ((univ.filter fun i => 0 < ψ i e).card : ℝ) ≤ limit d)
    (hv : ∀ v, ((univ.filter fun j => 0 < μ j v).card : ℝ) ≤ (d:ℝ)^K)
    (ht : ∀ j, ∀ C ∈ T j, C.card = width d)
    (hp : ∀ j, ∀ C ∈ T j, ∀ v ∈ C, 0 < μ j v)
    (ha : ∀ j, ∀ C ∈ T j, ∀ D ∈ T j, ∀ v ∈ C, v ∈ D → C = D) :
    ∃ B : Finset ↥P,
      (∀ e ∈ B, ∀ f ∈ B, f ≠ e → ∀ x ∈ e.val, ∀ y ∈ f.val, ∀ p : G.Walk x y,
        r0 < p.length) ∧
      (∀ i, 1 / (d : ℝ)^(3*r0) ≤ ∑ e ∈ B, ψ i e) ∧
      ∀ j, ∀ C ∈ T j, ((C ∩ blocked M B).card : ℝ) ≤ (width d : ℝ) / log d ^ 3 := by
  have hp' : Tests P ψ d := by
    refine ⟨fun i => ⟨fun e => (hw i e).1,fun e => ?_,(hm i).1,(hm i).2⟩,hr,hc⟩
    rw [scale,← pow_mul,Nat.mul_comm]
    exact (hw i e).2
  have hu : Protect.Intervals (fun _ : Empty => fun _ : V => (0:ℝ)) d ⌈K⌉₊
      (univ.biUnion T) := by
    refine ⟨?_,?_,fun i => i.elim⟩
    · intro C hC
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hC
      exact ht j _ hj
    intro v
    let A := univ.filter fun j => 0 < μ j v
    let Q (j) := (T j).filter fun C => v ∈ C
    have hh (j) : (Q j).card ≤ 1 :=
      card_le_one.mpr (fun C hC D hD => ha j _ (mem_filter.mp hC).1 _ (mem_filter.mp hD).1
        v (mem_filter.mp hC).2 (mem_filter.mp hD).2)
    have hs : ((univ.biUnion T).filter fun C => v ∈ C) ⊆ A.biUnion Q := by
      intro C hC
      obtain ⟨hC,hv'⟩ := mem_filter.mp hC
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hC
      exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hp j _ hj v hv'⟩,
        mem_filter.mpr ⟨hj,hv'⟩⟩
    refine (card_le_card hs).trans (card_biUnion_le.trans
      ((sum_le_sum (s := A) (fun j _ => hh j)).trans ?_))
    have hc' := (hv v).trans (Real.rpow_le_rpow_of_exponent_le hd.one (Nat.le_ceil K))
    rw [Real.rpow_natCast] at hc'
    simpa [A] using (show A.card ≤ d ^ ⌈K⌉₊ by exact_mod_cast hc')
  obtain ⟨B,hB⟩ := separate hd h hp' hu
  refine ⟨B,?_,?_,fun j C hC => hB.upper C (mem_biUnion.mpr ⟨j,mem_univ _,hC⟩)⟩
  · intro e he f hf hne x hx y hy p
    by_contra! hle
    apply hne (hB.separate e he f hf ?_)
    exact mem_biUnion.mpr ⟨x,by simpa using hx,mem_biUnion.mpr ⟨y,
      mem_filter.mpr ⟨mem_univ _,p,hle⟩,mem_filter.mpr ⟨mem_univ _,hy⟩⟩⟩
  · intro i
    have hh := hB.lower i
    rw [scale,← pow_mul,Nat.mul_comm] at hh
    exact hh

end LinearArboricity.Transfer
