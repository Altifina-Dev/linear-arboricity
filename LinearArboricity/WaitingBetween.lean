import LinearArboricity.WaitingOrientedTest

/-! On an ordinary passage, every edge of the segment strictly
between two other hits has a short return at its starting vertex. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal
open Directions Sequence

variable {V A : Type*} [Fintype V] {G : SimpleGraph V} {h : ℕ} {R : Finset (Sym2 V)}
    {large : V → Prop} {T : SegmentTest V h} {a : Sym2 V → V} {π : Continuation V A}
    {Q : Sequence G} {x : V → A} {i j k : ℕ}

lemma Sequence.back (b : Bool) (hi : 0 < i) (hij : i < j) (hj : j ≤ Q.len)
    (hs : j-i ≤ 10*h) (ht : Q.turn b j ∈ T.ends) :
    Q.turn b (i+1) ∈ directions G T.ends (10*h) (Q.turn b i) := by
  have hn : Q.turn b i ≠ Q.turn b j :=
    fun he => hij.ne (Q.distinct hi (by omega) hj he)
  obtain ⟨p,hp,hn⟩ := leave hij hj b hn
  refine mem_filter.mpr ⟨mem_univ _,_,ht,Q.adjacent b i (by omega),p.bypass,?_,?_⟩
  · exact (Walk.cons_isPath_iff _ _).mpr ⟨p.bypass_isPath,
      fun he => hn (p.support_bypass_subset he)⟩
  · rw [Walk.length_cons]
    have := p.length_bypass_le
    omega

lemma left_back (hi : i < j) (hj : j < Q.len) (hs : j-i ≤ 10*h)
    (ht : Q.atV i ∈ T.ends) :
    Q.atV (j-1) ∈ directions G T.ends (10*h) (Q.atV j) := by
  have hh : Q.turn true (Q.len-i) ∈ T.ends := by
    simpa [turn,Nat.sub_sub_self (show i ≤ Q.len by omega)] using ht
  have hu := Sequence.back (T := T) (Q := Q) (i := Q.len-j) (j := Q.len-i)
    true (by omega) (by omega) (by omega) (by omega) hh
  simpa [turn,show Q.len-(Q.len-j+1) = j-1 by omega,Nat.sub_sub_self hj.le] using hu

structure Passage (large : V → Prop) (R : Finset (Sym2 V)) (h : ℕ)
    (Q : Sequence G) (π : Continuation V A) (x : V → A) : Prop where
  follow : Q.passage π x
  internal : ∀ i, 0 < i → i < Q.len → large (Q.atV i)
  short : ∀ j k, j < k → k < Q.len → Q.edge j ∈ R → Q.edge k ∈ R → k+1-j ≤ 10*h

lemma Passage.between (p : Passage large R h Q π x) (t : Oriented large R T a)
    (hj : j < i) (hk : i < k) (hl : k < Q.len)
    (he : Q.edge i ∈ R) (hu : Q.edge j ∈ R) (hv : Q.edge k ∈ R) :
    a (Q.edge i) ∈ T.hits G π x := by
  have hs := p.short j k (by omega) hl hu hv
  unfold edge at he ⊢
  rcases t.direction _ _ he with ⟨ha,hb⟩|⟨ha,hb⟩
  · obtain ⟨hx,hy⟩ := hb (p.internal i (by omega) (by omega))
    rw [ha]
    refine mem_filter.mpr ⟨hx, Q.atV (i-1), left_back hj (by omega)
      (by omega) (t.ends _ _ hu).1,?_⟩
    rw [hy]
    exact π.sym _ _ _ _ (p.follow i (by omega) (by omega))
  · obtain ⟨hx,hy⟩ := hb (p.internal (i+1) (by omega) (by omega))
    rw [ha]
    refine mem_filter.mpr ⟨hx, Q.atV (i+1+1),
      Sequence.back (T := T) (Q := Q) (i := i+1) (j := k+1)
        false (by omega) (by omega) hl (by omega) (t.ends _ _ hv).2,?_⟩
    rw [hy]
    exact p.follow (i+1) (by omega) (by omega)

end LinearArboricity.Terminal
