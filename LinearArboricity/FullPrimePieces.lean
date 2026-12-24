import LinearArboricity.FullPrimeSeats
import LinearArboricity.PrimeBranch

/-! A packet has fewer free places on a copy already occupied by
sockets. Joint rounding enforces the share bound on every copy. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime.Marked

open Splitting Potential Scale Terminal Sockets

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m n : ℕ}
    {G H L M T U : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η s : ℝ} {o : V → V → Bool}
    {σ : Spec V} {S : Bag V} {w z : Dir V}

open Transfer

variable {F : SimpleGraph V} {P : Finset (Sym2 V)} {B : Finset ↥P} {g : ℕ}

noncomputable def free (σ : Spec V) (S : Bag V) (w : Dir V) (k : ℕ) (i : Copies V) :=
  (k : ℝ) - (atRow σ S w (original i) i.2).card

noncomputable def packet (σ : Spec V) (S : Bag V) (w : Dir V)
    (H F : SimpleGraph V) (o : V → V → Bool) (k : ℕ) : Packet V (Copies V) :=
  ⟨F.edgeFinset,lifted univ o H F.edgeFinset,original,free σ S w k⟩

omit [Fintype V] in
lemma Seats.room {E : Finset (Sym2 V)} (h : Seats σ S w E o k) (U : Finset (Sym2 V))
    (hu : U ⊆ E) (x : V) (i : Bool) :
    ((occupied U o x i).card : ℝ) ≤ k - (atRow σ S w x i).card := by
  rw [le_sub_iff_add_le,← Nat.cast_add]
  exact Nat.cast_le.mpr ((Nat.add_le_add_right (card_le_card (occupied_sub hu)) _).trans (h x i))

lemma allocate {f : Sym2 V → ℝ} {t : Copies V → ℝ}
    (hs : F ≤ H) (ho : DirectedSet F.edgeFinset o) (hq : Seats σ S w F.edgeFinset o (2*k))
    (hf : Values (lifted univ o H F.edgeFinset) original B (free σ S w (2*k)) (1/2) f t) :
    ∃ b z, Evenly σ S w (1/2) z ∧ Balance.Decides (F.edgeFinset \ B.image Subtype.val) f b ∧
      ∀ j, Seats σ (Balance.piece S z j) w (Balance.piece (F.edgeFinset \ B.image Subtype.val) b j) o k := by
  let W := F.edgeFinset \ B.image Subtype.val
  obtain ⟨b,z,hb,hz,_,hc⟩ := Sockets.split σ S w W (extremity o) id
    (fun e _ => hf.range e) (by norm_num : (0:ℝ) ≤ 1/2 ∧ (1:ℝ)/2 ≤ 1)
  refine ⟨b,z,hz,hb,fun j x i => ?_⟩
  let y : Copies V := (⟨x,mem_univ _⟩,i)
  have he := hf.exact_sum y
  have he' : atCopy (lifted univ o H F.edgeFinset) original y = occupied F.edgeFinset o x i :=
    at_occupied (all_kernel hs) ho y
  unfold live at he
  rw [he',← occupied_sdiff] at he
  rw [occupied,Balance.piece_fiber,atRow_piece]
  apply hc i x j k
  change Balance.target (occupied (F.edgeFinset \ B.image Subtype.val) o x i) f j +
    share (1/2) j * (atRow σ S w x i).card ≤ (k:ℝ)
  rw [Balance.target_eq he,halves]
  have hw : ((occupied W o x i).card : ℝ) ≤ free σ S w (2*k) y :=
    hq.room W sdiff_subset x i
  have hn := mul_nonneg (Balance.share_pos (hf.stub y) j) (sub_nonneg.mpr hw)
  exact (add_le_add_right (sub_le_self _ hn) _).trans (by
    change 1/2 * (((2*k:ℕ):ℝ) - (atRow σ S w x i).card) +
      1/2 * (atRow σ S w x i).card ≤ (k:ℝ)
    push_cast
    linarith)

lemma divide (he : Eligible G M P p) (hs : F ≤ H) (ho : DirectedSet F.edgeFinset o)
    (hq : Seats σ S w F.edgeFinset o (2*k))
    (hc : Certified G H p a F.edgeFinset (lifted univ o H F.edgeFinset)
      original X (free σ S w (2*k)) g l m (2*k : ℕ) (1/2) B) :
    ∃ (C : Bool → SimpleGraph V) (z : Dir V), Evenly σ S w (1/2) z ∧
      (∀ e, count (F \ moved B) e = count (C false) e + count (C true) e) ∧
      ∀ j, C j ≤ F ∧ Seats σ (Balance.piece S z j) w (C j).edgeFinset o k ∧
        Preserved G H p a F.edgeFinset (lifted univ o H F.edgeFinset)
          original X (free σ S w (2*k)) g l m (2*k : ℕ) (1/2) (C j).edgeFinset j := by
  obtain ⟨f,t,hf,hc⟩ := hc
  obtain ⟨b,z,hz,hb,hq'⟩ := allocate hs ho hq hf
  refine ⟨piece (F \ moved B) b,z,hz,piece_count _ _,?_⟩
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


end LinearArboricity.Payment.Prime.Marked
