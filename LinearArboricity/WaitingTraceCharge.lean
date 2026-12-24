import LinearArboricity.WaitingTraceRotate

/-! Total event weight at any one fragment. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Trace
open LocalLemma Sampling Sequence Directions Board

variable {V F I : Type*} [Fintype F] {G : SimpleGraph V} {P : I → Sequence G}
    {B : Board G F} {D l t N : ℕ} {f : F}
    {E : I → (F → Bool) → Prop} {S : Finset I} {c : I → Bool}

def Many (B : Board G F) (l t N : ℕ) :=
  ∀ P : Sequence G, P.len ≤ N → P.atV P.len = P.atV 0 →
    ∀ x c, B.runs x c P P.len →
    ∀ j, j+l ≤ P.len → 3*t < (chunk (B.label P) j l).card

noncomputable def cost (N D t : ℕ) := 2*((N : ℝ)+1)^5*((D : ℝ)+1)^2 * (1/2)^t

theorem charge (C : Serial B D) (hg : Girth G (4*l)) (hl : 0 < l) (ht : 0 < t)
    (hlen : ∀ i ∈ S, 2*l ≤ (P i).len ∧ 2 < (P i).len ∧ (P i).len ≤ N)
    (hf : ∀ i ∈ S, f ∈ seen (B.label (P i)) (P i).len)
    (hc : ∀ i ∈ S, (P i).atV (P i).len = (P i).atV 0)
    (hm : Many B l t N)
    (hr : ∀ i ∈ S, ∀ x, E i x → B.runs x (c i) (P i) (P i).len)
    (hs : ∀ i ∈ S, ∃ x, E i x)
    (hi : ∀ i ∈ S, ∀ j ∈ S, c i = c j → (P i).len = (P j).len →
      (∀ k, k ≤ (P i).len → (P i).atV k = (P j).atV k) → i = j) :
    ∑ i ∈ S, mean (weight fair) (event (E i)) ≤ cost N D t := by
  let U := fun r i => r < (P i).len ∧ B.label (P i) r = f
  refine le_trans (slice (S := S) (E := E) (range (N+1)) U
    (w := 2*((N : ℝ)+1)^4*((D : ℝ)+1)^2 * (1/2)^t) ?_ ?_) ?_
  · intro i h
    obtain ⟨r,h',he⟩ := mem_image.mp (hf i h)
    have h' := mem_range.mp h'
    have hh := (hlen i h).2.2
    exact ⟨r,mem_range.mpr (by omega),h',he⟩
  · intro r _
    let T := S.filter (U r)
    have hT : @Finset.filter I (U r) (Classical.decPred _) S = T := by
      unfold T
      congr 1
    rw [hT]
    let Q := fun i => if h : i ∈ T then
      rotated (P i) r (mem_filter.mp h).2.1 (hc i (mem_filter.mp h).1) else P i
    have hq (i) (h : i ∈ T) : Q i =
        rotated (P i) r (mem_filter.mp h).2.1 (hc i (mem_filter.mp h).1) := dif_pos h
    have hq' (i) (h : i ∈ T) : (Q i).len = (P i).len := by rw [hq i h]; rfl
    have hclose (i) (h : i ∈ T) : (Q i).atV (Q i).len = (Q i).atV 0 := by
      rw [hq' i h,hq i h]
      exact rotated_closed _ _
    have hrun (i) (h : i ∈ T) (x) (hx : E i x) : B.runs x (c i) (Q i) (Q i).len := by
      rw [hq' i h,hq i h]
      exact rotated_runs _ _ (hr i (mem_filter.mp h).1 x hx)
    refine first_edge (N := N) (S := T) (P := Q) (c := c) (f := f) C hg hl ht
      ?_ ?_ hclose ?_ hrun ?_
    · intro i h
      rw [hq' i h]
      exact hlen i (mem_filter.mp h).1
    · intro i h
      obtain ⟨_,hr,he⟩ := mem_filter.mp h
      rw [hq i h, Board.label, rotated_edge _ _ (lt_trans (Nat.zero_lt_succ 1)
        (hlen i (mem_filter.mp h).1).2.1), show shift (P i).len r 0 = r by
          unfold shift; split <;> omega]
      exact he
    · intro i h
      obtain ⟨x,hx⟩ := hs i (mem_filter.mp h).1
      exact hm _ ((hq' i h).trans_le (hlen i (mem_filter.mp h).1).2.2)
        (hclose i h) _ _ (hrun i h x hx)
    · intro i h j h' he hn hk
      rw [hq' i h,hq' j h'] at hn
      rw [hq' i h,hq i h,hq j h'] at hk
      exact hi _ (mem_filter.mp h).1 _ (mem_filter.mp h').1 he hn
        (rotated_inj _ _ _ _ hn hk)
  · rw [card_range,cost]
    push_cast
    exact le_of_eq (by ring)

end LinearArboricity.Terminal.Trace
