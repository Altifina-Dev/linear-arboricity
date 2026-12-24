import LinearArboricity.PrimePackets
import LinearArboricity.PrimeAccount
import LinearArboricity.Branch

/-! Rounding for the primed case. Every copy has exactly k
positions. The unfilled positions absorb fractional discrepancies. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {G H L M F : SimpleGraph V} {X : Finset V}
    {p k l g m : ℕ} {a : V → V → ℕ} {o : V → V → Bool}
    {P E : Finset (Sym2 V)} {B : Finset ↥P}

lemma all_kernel (h : F ≤ H) : F.edgeFinset ⊆ kernelSet H univ := by
  intro e he
  exact mem_filter.mpr ⟨mem_edgeFinset.mpr (edgeSet_mono h (mem_edgeFinset.mp he)),
    fun _ _ => mem_univ _⟩

lemma halves (i : Bool) : share (1/2) i = 1/2 := by
  cases i <;> norm_num [share,Sampling.coin]

lemma exact_piece (he : E ⊆ F.edgeFinset) :
    (fromEdgeSet (↑E : Set (Sym2 V))).edgeFinset = E := by
  ext e
  rw [mem_edgeFinset,edgeSet_fromEdgeSet]
  exact ⟨fun h => h.1,fun h => ⟨h,F.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (he h))⟩⟩

noncomputable def piece (F : SimpleGraph V) (b : Sym2 V → Bool) (i : Bool) :=
  fromEdgeSet (↑(Balance.piece F.edgeFinset b i) : Set (Sym2 V))

lemma piece_set (F : SimpleGraph V) (b : Sym2 V → Bool) (i : Bool) :
    (piece F b i).edgeFinset = Balance.piece F.edgeFinset b i :=
  by
    ext e
    rw [mem_edgeFinset,piece,edgeSet_fromEdgeSet]
    exact ⟨fun h => h.1,fun h => ⟨h,F.not_isDiag_of_mem_edgeSet
      (mem_edgeFinset.mp (mem_filter.mp h).1)⟩⟩

lemma piece_count (F : SimpleGraph V) (b : Sym2 V → Bool) (e : Sym2 V) :
    count F e = count (piece F b false) e + count (piece F b true) e := by
  have hh (i : Bool) : e ∈ (piece F b i).edgeSet ↔ e ∈ F.edgeSet ∧ b e = i := by
    rw [← mem_edgeFinset,piece_set]
    simp [Balance.piece]
  cases hb : b e <;> simp [count,tick,hh,hb]

lemma after_transfer (he : Eligible G M P p) (F : SimpleGraph V) (B : Finset ↥P) :
    edgeList (F \ moved B) = F.edgeFinset \ B.image Subtype.val := by
  ext e
  rw [mem_sdiff,mem_list,mem_edgeFinset,edgeSet_sdiff,Set.mem_diff,
    Books.moved_iff he,mem_image]

abbrev Copies (V : Type u) [Fintype V] := Copy (univ : Finset V)

noncomputable def packet (H F : SimpleGraph V) (o : V → V → Bool) (k : ℕ) :
    Packet V (Copies V) :=
  ⟨F.edgeFinset,lifted univ o H F.edgeFinset,original,fun _ => k⟩

lemma allocate {f : Sym2 V → ℝ} {t : Copies V → ℝ}
    (hs : F ≤ H) (ho : DirectedSet F.edgeFinset o) (hq : Quota F.edgeFinset o (2*k))
    (hf : Values (lifted univ o H F.edgeFinset) original B (fun _ => (2*k : ℕ)) (1/2) f t) :
    ∃ b, Balance.Decides (F.edgeFinset \ B.image Subtype.val) f b ∧
      ∀ j, Quota (Balance.piece (F.edgeFinset \ B.image Subtype.val) b j) o k := by
  let W := F.edgeFinset \ B.image Subtype.val
  obtain ⟨b,hb,hc⟩ := Balance.nested_split W (extremity o) id (fun e _ => hf.range e)
  refine ⟨b,hb,fun j => ⟨fun x i => ?_⟩⟩
  let y : Copies V := (⟨x,mem_univ _⟩,i)
  have he := hf.exact_sum y
  have he' : atCopy (lifted univ o H F.edgeFinset) original y = occupied F.edgeFinset o x i :=
    at_occupied (all_kernel hs) ho y
  unfold live at he
  rw [he',← occupied_sdiff] at he
  rw [occupied,Balance.piece_fiber]
  apply ((hc i).1 x).capacity
  change Balance.target (occupied (F.edgeFinset \ B.image Subtype.val) o x i) f j ≤ (k:ℝ)
  rw [Balance.target_eq he,halves]
  have hw : ((occupied W o x i).card : ℝ) ≤ (2*k:ℕ) :=
    Nat.cast_le.mpr ((card_le_card (occupied_sub sdiff_subset)).trans (hq.size x i))
  refine le_trans (sub_le_self _ (mul_nonneg (Balance.share_pos (hf.stub y) j)
    (sub_nonneg.mpr hw))) ?_
  push_cast
  linarith

lemma divide (he : Eligible G M P p) (hs : F ≤ H) (ho : DirectedSet F.edgeFinset o)
    (hq : Quota F.edgeFinset o (2*k))
    (hc : Certified G H p a F.edgeFinset (lifted univ o H F.edgeFinset)
      original X (fun _ => (2*k : ℕ)) g l m (2*k : ℕ) (1/2) B) :
    ∃ C : Bool → SimpleGraph V,
      (∀ e, count (F \ moved B) e = count (C false) e + count (C true) e) ∧
      ∀ j, C j ≤ F ∧ Quota (C j).edgeFinset o k ∧
        Preserved G H p a F.edgeFinset (lifted univ o H F.edgeFinset)
          original X (fun _ => (2*k : ℕ)) g l m (2*k : ℕ) (1/2) (C j).edgeFinset j := by
  obtain ⟨f,t,hf,hc⟩ := hc
  obtain ⟨b,hb,hq'⟩ := allocate hs ho hq hf
  refine ⟨piece (F \ moved B) b,piece_count _ _,?_⟩
  intro j
  have hs' : Balance.piece (F.edgeFinset \ B.image Subtype.val) b j ⊆ F.edgeFinset :=
    (filter_subset _ _).trans sdiff_subset
  have ht : Takes F.edgeFinset (Balance.piece (F.edgeFinset \ B.image Subtype.val) b j)
      B f j := by
    refine ⟨hs',fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).2,?_⟩
    intro e hh
    obtain ⟨hm,hz⟩ := mem_filter.mp hh
    cases j
    · exact fun h => by have := (hb _ hm).2 h; simp [this] at hz
    · exact fun h => by have := (hb _ hm).1 h; simp [this] at hz
  have hw := after_transfer he F B
  unfold edgeList at hw
  rw [piece_set,hw]
  refine ⟨?_,hq' j,hc _ j ht⟩
  intro x y he'
  apply (mem_edgeFinset (G := F) (e := s(x,y))).mp
  apply hs'
  rw [← hw,← piece_set]
  exact mem_edgeFinset.mpr he'

end LinearArboricity.Payment.Prime
