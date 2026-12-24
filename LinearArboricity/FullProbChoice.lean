import LinearArboricity.BalancedChoice
import LinearArboricity.RoundArcs

/-! Rounding and balanced choice. A function c records the partition
of the union of the finite sets into the target classes. -/

open Finset
open scoped Classical

namespace LinearArboricity.FullProb

variable {I J E : Type*} [Fintype I] [Fintype J]

/-- Hall's matching criterion in the equal-size form used in §3. -/
theorem matching_iff (A : I → Finset J) (hc : Fintype.card I = Fintype.card J) :
    (∀ S : Finset I, S.card ≤ (S.biUnion A).card) ↔ ∃ e : I ≃ J, ∀ i, e i ∈ A i := by
  rw [all_card_le_biUnion_card_iff_existsInjective']
  constructor
  · rintro ⟨f,hf,hs⟩
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hc⟩),hs⟩
  · rintro ⟨e,he⟩
    exact ⟨e,e.injective,he⟩

/-- Lemma 3.9 for pairwise disjoint sets in an arbitrary ambient type.
Every selected element has positive mass. -/
theorem balanced_choice (S : I → Finset E) (hd : Pairwise fun i j => Disjoint (S i) (S j))
    (p : E → ℝ) (c : E → J) (hp : ∀ i, ∀ e ∈ S i, 0 ≤ p e)
    (hs : ∀ i, ∑ e ∈ S i, p e = 1) :
    ∃ a : I → E, (∀ i, a i ∈ S i ∧ 0 < p (a i)) ∧ Function.Injective a ∧
      ∀ j, (univ.filter fun i => c (a i) = j).card ≤
        ⌈∑ e ∈ (univ.biUnion S).filter (fun e => c e = j), p e⌉₊ := by
  let w (i : I) (j : J) := ∑ e ∈ (S i).filter (fun e => c e = j), p e
  have hw (i j) : 0 ≤ w i j := sum_nonneg fun e he => hp i e (mem_filter.mp he).1
  have hr (i) : ∑ j, w i j = 1 := (sum_fiberwise (S i) c p).trans (hs i)
  obtain ⟨f,hf,hb⟩ := Balance.assign hw hr
    (fun j => Nat.le_ceil (∑ i, w i j))
  have he (i) : ∃ e ∈ S i, 0 < p e ∧ c e = f i := by
    by_contra! h
    apply (hf i).not_ge
    refine sum_nonpos fun e he => le_of_not_gt fun hpos => ?_
    obtain ⟨he,hc⟩ := mem_filter.mp he
    exact h e he hpos hc
  choose a ha hp' hc using he
  refine ⟨a,fun i => ⟨ha i,hp' i⟩,fun i j he => by_contra fun hn =>
    disjoint_left.mp (hd hn) (ha i) (he.symm ▸ ha j),?_⟩
  intro j
  have hh : ∑ e ∈ (univ.biUnion S).filter (fun e => c e = j), p e = ∑ i, w i j := by
    rw [sum_filter,sum_biUnion (fun i _ j _ hij => hd hij)]
    simp only [w,sum_filter]
  simp_rw [hc,hh]
  exact hb j

end LinearArboricity.FullProb
