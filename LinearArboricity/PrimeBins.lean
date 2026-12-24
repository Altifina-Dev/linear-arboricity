import LinearArboricity.PrimePieces
import LinearArboricity.PaymentFraction
import LinearArboricity.ClearPairs

/-!
Directed halving with one distinguished bin at each copy. All
positions of short cycles or leading to blocked vertices are in
these bins until the three conflict rounds.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Splitting Potential Scale Terminal Separation

universe u

variable {V : Type u} [Fintype V] {k n l : ℕ} {G F H : SimpleGraph V}
    {X : Finset V} {o : V → V → Bool} {C : V → Finset V}

noncomputable def flagAt (C : V → Finset V) (x y : V) := decide (y ∈ C x)

lemma bin_size (ho : DirectedSet F.edgeFinset o) (C : V → Finset V) (x : V) (i : Bool) :
    (category F.edgeFinset ∅ o (flagAt C) x i true).card =
      (Balance.piece (F.neighborFinset x ∩ C x) (o x) i).card := by
  let W := Balance.piece (F.neighborFinset x ∩ C x) (o x) i
  have hh : category F.edgeFinset ∅ o (flagAt C) x i true = W.image (fun y => s(x,y)) := by
    ext e
    constructor
    · intro he
      obtain ⟨hm,_,ht⟩ := in_category.mp he
      obtain ⟨he,hx⟩ := mem_occupied.mp hm
      have hh := extremity_edge o i e
      have ha := ho.oriented he i
      rw [hx] at hh ha
      have hy : F.Adj x (extremity o (!i) e) := by
        rw [← mem_edgeSet,hh]
        exact mem_edgeFinset.mp he
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_inter.mpr
        ⟨(mem_neighborFinset _ _ _).mpr hy,of_decide_eq_true ht⟩,ha⟩,hh⟩
    · intro he
      obtain ⟨y,hy,rfl⟩ := mem_image.mp he
      obtain ⟨hy,hi⟩ := mem_filter.mp hy
      obtain ⟨ha,hc⟩ := mem_inter.mp hy
      have hf : s(x,y) ∈ F.edgeFinset := mem_edgeFinset.mpr ((mem_neighborFinset _ _ _).mp ha)
      obtain ⟨h₁,h₂⟩ := ho.at_end hf hi
      exact in_category.mpr ⟨mem_occupied.mpr ⟨hf,h₁⟩,notMem_empty _,by simp [flagAt,h₂,hc]⟩
  rw [hh,card_image_of_injective]
  intro y z hyz
  rcases Sym2.eq_iff.mp hyz with h|h
  · exact h.2
  · exact h.2.trans h.1

structure Binned (F : SimpleGraph V) (C : V → Finset V) (o : V → V → Bool)
    (k n : ℕ) : Prop where
  directed : DirectedSet F.edgeFinset o
  quota : Quota F.edgeFinset o k
  bound : ∀ x i, (category F.edgeFinset ∅ o (flagAt C) x i true).card ≤ n

lemma Binned.beginning (ho : DirectedSet F.edgeFinset o) (hq : Quota F.edgeFinset o k)
    (h : ∀ x, (C x).card ≤ n) : Binned F C o k n := by
  refine ⟨ho,hq,fun x i => ?_⟩
  rw [bin_size ho]
  exact (card_le_card ((filter_subset _ _).trans inter_subset_right)).trans (h x)

lemma Binned.degree (h : Binned F C o k n) (v : V) : F.degree v ≤ 2*k := by
  have hh := Coarse.portion_degree h.directed h.quota F v
  rwa [show portion F F.edgeFinset = F from portion_full (le_refl F)] at hh

lemma Binned.endpoints (h : Binned F C o k n) (v : V) :
    (F.neighborFinset v ∩ C v).card ≤ 2*n := by
  rw [← Balance.piece_count _ (o v),← bin_size h.directed,← bin_size h.directed,two_mul]
  exact Nat.add_le_add (h.bound v false) (h.bound v true)

lemma Binned.split (h : Binned F C o (2*k) (2*n)) :
    ∃ B : Bool → SimpleGraph V,
      (∀ e, Payment.count F e = Payment.count (B false) e + Payment.count (B true) e) ∧
      ∀ j, B j ≤ F ∧ Binned (B j) C o k n := by
  have hf : Flow ∅ ∅ o (1/2) (fun _ => 1/2) := by
    refine ⟨fun _ => by norm_num,fun _ _ => rfl,fun _ _ => ⟨0,by norm_num,?_⟩⟩
    simp [mul_comm]
  obtain ⟨b,hb⟩ := hf.halves (T := F.edgeFinset) (flagAt C) (empty_subset _) (by simp)
  refine ⟨piece F b,piece_count F b,?_⟩
  intro j
  have he : (k : ℝ) = share (1/2) j * ((2*k:ℕ):ℝ) := by rw [halves]; push_cast; ring
  have ha := hb.allocate hf (empty_subset _) h.quota (by norm_num) he (by simp)
  rw [sdiff_empty] at ha
  have hs : piece F b j ≤ F := by
    intro x y he
    have hh : s(x,y) ∈ (piece F b j).edgeFinset := mem_edgeFinset.mpr he
    rw [piece_set] at hh
    exact mem_edgeFinset.mp (mem_filter.mp hh).1
  refine ⟨hs,⟨?_,?_,?_⟩⟩
  · exact h.directed.sub (fun _ he => mem_edgeFinset.mpr
      (edgeSet_mono hs (mem_edgeFinset.mp he)))
  · rw [piece_set]
    exact ha.space
  · intro x i
    rw [piece_set]
    have hh := (abs_lt.mp (ha.other x i true)).2
    rw [halves] at hh
    have hn := (Nat.cast_le (α := ℝ)).mpr (h.bound x i)
    push_cast at hn
    apply Nat.le_of_lt_succ
    rw [← Nat.cast_lt (α := ℝ),Nat.cast_succ]
    linarith only [hn,hh]

end LinearArboricity.Payment.Prime
