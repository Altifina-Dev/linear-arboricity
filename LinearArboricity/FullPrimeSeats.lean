import LinearArboricity.PrimeBins
import LinearArboricity.FullSocketBounds
import LinearArboricity.FullSocketSplit
import LinearArboricity.FullSocketFill

/-! Initial orientation of marked positions. Each socket is assigned
to one of the two copies at its site. -/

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

def Seats (σ : Spec V) (S : Bag V) (w : Dir V) (E : Finset (Sym2 V))
    (o : V → V → Bool) (k : ℕ) :=
  ∀ x i, (occupied E o x i).card + (atRow σ S w x i).card ≤ k

omit [Fintype V] in
lemma Seats.quota {E : Finset (Sym2 V)} (h : Seats σ S w E o k) : Quota E o k :=
  ⟨fun x i => (Nat.le_add_right _ _).trans (h x i)⟩

lemma degree_sum (ho : DirectedSet H.edgeFinset o) (x : V) :
    (occupied H.edgeFinset o x false).card + (occupied H.edgeFinset o x true).card =
      H.degree x := by
  have hh (i : Bool) : (occupied H.edgeFinset o x i).card =
      (Balance.piece (H.neighborFinset x) (o x) i).card := by
    simpa [category,flagAt] using bin_size ho (fun _ => univ) x i
  rw [hh,hh,Balance.piece_count,card_neighborFinset_eq_degree]

lemma Seats.degree (h : Seats σ S w H.edgeFinset o k) (ho : DirectedSet H.edgeFinset o)
    (x : V) : H.degree x + (row σ S x).card ≤ 2*k := by
  have hf := h x false
  have ht := h x true
  unfold atRow at hf ht
  rw [← degree_sum ho,← Balance.piece_count (row σ S x) w]
  omega

lemma occupy (ho : DirectedSet H.edgeFinset o) (hq : Quota H.edgeFinset o n)
    (hd : ∀ v, H.degree v + (row σ S v).card ≤ 2*n) :
    ∃ w, Seats σ S w H.edgeFinset o n := by
  choose L hL hsize using fun v => exists_subset_card_eq
    (min_le_left (row σ S v).card (n - (occupied H.edgeFinset o v false).card))
  let w : Dir V := fun e => decide (e ∉ L (σ.site e))
  refine ⟨w,fun v i => ?_⟩
  have hh : atRow σ S w v false = L v := by
    ext e
    constructor
    · intro he
      obtain ⟨ht,hh⟩ := mem_filter.mp he
      simpa [w,(mem_filter.mp ht).2] using hh
    · intro he
      exact mem_filter.mpr ⟨hL v he,by simp [w,(mem_filter.mp (hL v he)).2,he]⟩
  have hs : (atRow σ S w v false).card + (atRow σ S w v true).card = (row σ S v).card :=
    Balance.piece_count _ _
  rw [hh] at hs
  have hf := hq.size v false
  have ht := hq.size v true
  have hsum := degree_sum ho v
  have hdeg := hd v
  have hc := hsize v
  cases i
  · rw [hh]
    omega
  · omega

end LinearArboricity.Payment.Prime.Marked
