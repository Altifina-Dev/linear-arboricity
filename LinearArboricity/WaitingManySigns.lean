import LinearArboricity.WaitingSegments

/-! Claim on the number of independent signs met by an eligible path. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal
open Sequence

variable {F I V A : Type*} [Fintype V] {G : SimpleGraph V} {n h b c m : ℕ}
    {large : V → Prop} {π : Continuation V A} {x : V → A}

theorem many_signs (frag : ℕ → F) (ordinary : ℕ → Prop) (raw : ℕ → Sym2 V)
    (routes : F → Finset I) (q : I → Sequence G)
    (hh : 0 < h) (hl : 100*h ≤ n) (hb : 100*(m*b) ≤ n) (hc : 100*(m*c) ≤ h)
    (he : ∀ f, (exceptional n ordinary frag f).card ≤ b)
    (hf : ∀ f, (routes f).card ≤ c)
    (hr : ∀ i < n, ∀ k < n, ordinary i → ordinary k → raw i = raw k → i = k)
    (hcover : ∀ i < n, ordinary i → ∃ j ∈ routes (frag i), (q j).hit (raw i))
    (ht : ∀ j ∈ range (n/h), ∃ (T : SegmentTest V h) (a : Sym2 V → V),
      Oriented large (segmentEdges ordinary raw h j) T a ∧ ¬ T.crowded G π x)
    (hp : ∀ f, ∀ i ∈ routes f, ∀ j ∈ range (n/h),
      Passage large (segmentEdges ordinary raw h j) h (q i) π x) :
    m < ((range n).image frag).card := by
  by_contra! hsmall
  obtain ⟨j,hj,hblock⟩ := dense_block frag ordinary hh hl hb hsmall he
  let S := (range n).image frag
  let B := S.biUnion routes
  have hb' : B.card ≤ m*c := by
    refine card_biUnion_le.trans ((sum_le_sum (s := S) (fun f _ => hf f)).trans ?_)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hsmall
  obtain ⟨T,a,hor,hfew⟩ := ht j hj
  have hp' (i) (hi : i ∈ B) :
      Passage large (segmentEdges ordinary raw h j) h (q i) π x := by
    obtain ⟨f,_,hi⟩ := mem_biUnion.mp hi
    exact hp f i hi j hj
  have hc' (e) (he : e ∈ segmentEdges ordinary raw h j) :
      ∃ i ∈ B, (q i).hit e := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp he
    obtain ⟨hk,hu⟩ := mem_filter.mp hk
    have hu' := (Nat.mul_le_mul_right h (mem_range.mp hj)).trans (Nat.div_mul_le_self n h)
    rw [Nat.succ_mul] at hu'
    have hh' : j*h+k < n := (Nat.add_lt_add_left (mem_range.mp hk) _).trans_le hu'
    obtain ⟨i,hi,hx⟩ := hcover _ hh' hu
    exact ⟨i,mem_biUnion.mpr ⟨_,mem_image_of_mem frag (mem_range.mpr hh'),hi⟩,hx⟩
  have hs := few_edges hor B q hp' hc' hfew ((Nat.mul_le_mul_left 100 hb').trans hc)
  rw [segment_card ordinary raw hj hr] at hs
  exact hs.not_ge hblock

end LinearArboricity.Terminal
