import LinearArboricity.FullLineBound

/-! The old real-edge bins are unchanged. -/

open Finset
open scoped Classical

namespace LinearArboricity.Sockets.Line
open Channel Balance Splitting Potential

universe u

variable {V J I U C : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    [Fintype C]

variable {l : Labels U J I V}
    {T E S : I → Bag V} {M : Bag V} {σ : Spec V} {u₀ : Dir V}
    {o : I → V → V → Bool} {c : I → V → V → C}
    {k : ℕ} {f : I → Sym2 V → ℝ} {z : Arc V I U → ℤ}
    {D : Node (V ⊕ Sym2 V) J I (Option (Option C)) → ℤ}

noncomputable def children (S : I → Bag V) (w : I → Dir V) (i : I × Bool) :=
  piece (S i.1) (w i.1) i.2

omit [Fintype C] [Fintype J] in
theorem Plan.room (h : Plan l (site σ u₀ S E o c) (active S T M) f z D)
    (hd : ∀ i, Disjoint (T i) (S i)) (hs : ∀ i, E i ⊆ T i)
    (hq : RoomFor σ u₀ S l T o (2*k))
    (hf : ∀ i, Flow (E i) M (o i) (1/2) (f i)) :
    RoomFor σ u₀ (children S (pick z)) (l.branch (Channel.mark z)) (Channel.subset T M z)
      (o ∘ Prod.fst) k := by
  rintro ⟨i,d⟩ v b
  rw [branch_stripe,children,atRow_piece]
  exact h.bound hd hs hq hf i v b d

omit [Fintype C] [Fintype J] in
theorem Plan.bins (h : Plan l (site σ u₀ S E o c) (active S T M) f z D)
    (hd : ∀ i, Disjoint (T i) (S i)) (i : I) (v : V) (b : Bool) (x : Option C) :
    Fair (fiber (T i \ M) (Channel.bins E o c i b) (v,x)) (f i) (pick z i) := by
  rw [← real_at E M σ u₀ o c hd]
  exact h.fair i (.inl v) b (some x)

omit [Fintype C] [Fintype J] in
theorem Plan.main (h : Plan l (site σ u₀ S E o c) (active S T M) f z D)
    (hd : ∀ i, Disjoint (T i) (S i))
    (hs : ∀ i, E i ⊆ T i) (i : I) (v : V) (b : Bool) :
    Fair (occupied (E i) (o i) v b \ M) (f i) (pick z i) := by
  rw [← code_main (c := c i) (hs i)]
  exact h.bins hd i v b none

omit [Fintype C] [Fintype J] in
theorem Plan.extra (h : Plan l (site σ u₀ S E o c) (active S T M) f z D)
    (hd : ∀ i, Disjoint (T i) (S i))
    (hm : ∀ i e, e ∈ T i → e ∈ M → e ∈ E i) (i : I) (v : V) (b : Bool) (x : C) :
    Fair (category (T i) (E i) (o i) (c i) v b x) (f i) (pick z i) := by
  rw [← code_other (hm i)]
  exact h.bins hd i v b (some x)

omit [Fintype C] [Fintype J] in
theorem Plan.allocated (h : Plan l (site σ u₀ S E o c) (active S T M) f z D)
    (hd : ∀ i, Disjoint (T i) (S i))
    (hs : ∀ i, E i ⊆ T i) (hq : RoomFor σ u₀ S l T o (2*k))
    (hf : ∀ i, Flow (E i) M (o i) (1/2) (f i))
    (hm : ∀ i e, e ∈ T i → e ∈ M → e ∈ E i) (i : I) (d : Bool) :
    Allocated (T i) (E i) M (o i) (c i) (1/2) (Channel.subset T M z (i,d)) d k := by
  refine ⟨filter_subset _ _,⟨fun v b => by
    have hb := h.bound hd hs hq hf i v b d
    change (occupied (piece (T i \ M) (pick z i) d) (o i) v b).card ≤ k
    omega⟩,?_,?_⟩
  · intro v b
    obtain ⟨t,ht,ht'⟩ := (hf i).totals v b
    simp only [Channel.subset,piece_main (hs i)]
    exact (h.main hd hs i v b).accuracy ht (Nat.cast_le.mpr (card_le_card sdiff_subset)) ht' d
  · intro v b p
    have hh := h.extra hd hm i v b p d
    have hc : ∀ e ∈ category (T i) (E i) (o i) (c i) v b p, f i e = 1/2 :=
      fun e he => (hf i).other e (mem_filter.mp he).2.1
    rw [target_const hc] at hh
    simp only [Channel.subset,piece_other (hm i)]
    exact hh


end LinearArboricity.Sockets.Line
