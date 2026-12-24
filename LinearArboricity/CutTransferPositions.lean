import LinearArboricity.CutTransferReplacement

/-! Reconstructing a matching of all ports from a Hamilton cycle on outside paths. -/

open Finset Equiv
open scoped Classical

namespace LinearArboricity.Cut.Join

variable {U I : Type*} [Fintype U] [Fintype I] {p : U → U} {b : U → Bool}

structure Positions (p : U → U) (I : Type*) where
  head : I → U
  tail : I → U
  heads : Function.Injective head
  tails : Function.Injective tail
  sep : ∀ i j, head i ≠ tail j
  cover : ∀ x, (∃ i, head i = x) ∨ ∃ i, tail i = x
  paths : Perm I
  outside : ∀ i, p (tail i) = head (paths i)

namespace Positions

variable (d : Positions p I)

omit [Fintype U] [Fintype I] in
theorem reconstruct (q : Perm I)
    (hc : ∀ i j, ∃ n : ℕ, ((d.paths.trans q)^n) i = j)
    (hb : ∀ i, b (d.head i) ≠ b (d.tail (q i))) :
    ∃ r : U → U, Pairing r ∧ (∀ x, b (r x) ≠ b x) ∧ (∀ x y, Linked p r x y) ∧
      (∀ i, r (d.head i) = d.tail (q i)) ∧ ∀ i, r (d.tail (q i)) = d.head i := by
  let rel (x y : U) := ∃ i, (x = d.head i ∧ y = d.tail (q i)) ∨
    (x = d.tail (q i) ∧ y = d.head i)
  have he (x : U) : ∃ y, rel x y := by
    rcases d.cover x with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · exact ⟨_,i,Or.inl ⟨rfl,rfl⟩⟩
    obtain ⟨i,rfl⟩ := q.surjective j
    exact ⟨_,i,Or.inr ⟨rfl,rfl⟩⟩
  choose r hr using he
  have hh (i : I) : r (d.head i) = d.tail (q i) := by
    obtain ⟨j,⟨he,hj⟩ | ⟨he,hj⟩⟩ := hr (d.head i)
    · exact hj.trans (congrArg (fun z ↦ d.tail (q z)) (d.heads he).symm)
    · exact False.elim (d.sep _ _ he)
  have ht (i : I) : r (d.tail (q i)) = d.head i := by
    obtain ⟨j,⟨he,hj⟩ | ⟨he,hj⟩⟩ := hr (d.tail (q i))
    · exact False.elim (d.sep _ _ he.symm)
    · exact hj.trans (congrArg d.head (q.injective (d.tails he)).symm)
  have hu (x) : r (r x) = x ∧ b (r x) ≠ b x := by
    rcases d.cover x with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · rw [hh,ht]
      exact ⟨rfl,(hb i).symm⟩
    obtain ⟨i,rfl⟩ := q.surjective j
    rw [ht,hh]
    exact ⟨rfl,hb i⟩
  refine ⟨r,⟨fun x ↦ (hu x).1,fun x he ↦ (hu x).2 (congrArg b he)⟩,
    fun x ↦ (hu x).2,?_,hh,ht⟩
  intro x y g hp hg
  have hv (i : I) : g (d.head i) = g (d.tail (q i)) :=
    (hg _).trans (congrArg g (hh i))
  have hs (i : I) : g (d.tail i) = g (d.tail (d.paths.trans q i)) :=
    (hp _).trans ((congrArg g (d.outside i)).trans (hv _))
  have hx (x : U) : ∃ i, g x = g (d.tail i) := by
    rcases d.cover x with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact ⟨_,hv i⟩
    · exact ⟨i,rfl⟩
  obtain ⟨i,hi⟩ := hx x
  obtain ⟨j,hj⟩ := hx y
  rw [hi,hj]
  obtain ⟨n,rfl⟩ := hc i j
  clear hj
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply]
    exact ih.trans (hs _)

omit [Fintype U] in
theorem one {E : I → I → Prop} (h : Solves E)
    (hb : ∀ i j, E i j → b (d.head i) ≠ b (d.tail j)) :
    ∃ r : U → U, Pairing r ∧ (∀ x, b (r x) ≠ b x) ∧ (∀ x y, Linked p r x y) ∧
      ∀ i, ∃ j, E i j ∧ r (d.head i) = d.tail j := by
  obtain ⟨q,hq,hc⟩ := undivided h d.paths
  obtain ⟨r,hr,hb,hl,hh,_⟩ := d.reconstruct q hc (fun i ↦ hb i _ (hq i))
  exact ⟨r,hr,hb,hl,fun i ↦ ⟨_,hq i,hh i⟩⟩

omit [Fintype U] in
theorem two {X Y : Type*} [Fintype X] [Fintype Y] (s : Positions p (X ⊕ Y))
    {E : X → X → Prop} {D : Y → Y → Prop} (he : Solves E) (hd : Solves D)
    (hx : ∃ i j, s.paths (.inl i) = .inr j)
    (hl : ∀ i j, E i j → b (s.head (.inl i)) ≠ b (s.tail (.inl j)))
    (hr : ∀ i j, D i j → b (s.head (.inr i)) ≠ b (s.tail (.inr j))) :
    ∃ r : U → U, Pairing r ∧ (∀ x, b (r x) ≠ b x) ∧ (∀ x y, Linked p r x y) ∧
      (∀ i, ∃ j, E i j ∧ r (s.head (.inl i)) = s.tail (.inl j)) ∧
      ∀ i, ∃ j, D i j ∧ r (s.head (.inr i)) = s.tail (.inr j) := by
  obtain ⟨q,r,hq,hr',hc⟩ := divided he hd s.paths hx
  have hb (i) : b (s.head i) ≠ b (s.tail (sumCongr q r i)) := by
    rcases i with i | i
    · exact hl _ _ (hq i)
    · exact hr _ _ (hr' i)
  obtain ⟨R,hR,hs,hc',hh,_⟩ := s.reconstruct _ hc hb
  exact ⟨R,hR,hs,hc',fun i ↦ ⟨_,hq i,hh (.inl i)⟩,fun i ↦ ⟨_,hr' i,hh (.inr i)⟩⟩

end Positions
end LinearArboricity.Cut.Join
