import LinearArboricity.WaitingTraceDecode

/-! Probability charge for traces with the same initial fragment. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Trace
open LocalLemma Sampling Sequence Directions Board

variable {V F I K : Type*} [Fintype F] {G : SimpleGraph V} {P : I → Sequence G}
    {B : Board G F} {D l t a b r n u v : ℕ} {C : Serial B D} {f : F}
    {E : I → (F → Bool) → Prop} {S : Finset I} {c : I → Bool}

lemma slice (T : Finset K) (U : K → I → Prop) {w : ℝ} (h : ∀ i ∈ S, ∃ k ∈ T, U k i)
    (hs : ∀ k ∈ T, ∑ i ∈ S.filter (U k), mean (weight fair) (event (E i)) ≤ w) :
    ∑ i ∈ S, mean (weight fair) (event (E i)) ≤ T.card * w := by
  let z i := mean (weight fair) (event (E i))
  have hz (i) : 0 ≤ z i := sum_nonneg fun x _ => mul_nonneg (pos x) (event_nn _ _)
  have he (i) (hi : i ∈ S) : z i ≤ ∑ k ∈ T, if U k i then z i else 0 := by
    obtain ⟨k,hk,h'⟩ := h i hi
    have hu := single_le_sum (f := fun k => if U k i then z i else 0)
      (fun _ _ => by dsimp only; split; exact hz i; exact le_rfl) hk
    simpa only [if_pos h'] using hu
  refine (sum_le_sum he).trans ?_
  rw [sum_comm]
  simpa only [sum_filter,sum_const,nsmul_eq_mul,z] using sum_le_sum hs

def matchCode (B : Board G F) (C : Serial B D) (P : Sequence G)
    (c : Bool) (f : F) (l t n a b r u v : ℕ) (d : Bool) :=
  Plan B P l t a b r ∧ P.len = n ∧ B.label P 0 = f ∧ C.read P 0 = u ∧
    C.target P b = v ∧ c = d

lemma fixed_sum (hg : Girth G (4*l)) {d : Bool}
    (hm : ∀ i ∈ S, matchCode B C (P i) (c i) f l t n a b r u v d)
    (hr : ∀ i ∈ S, ∀ x, E i x → B.runs x (c i) (P i) (P i).len)
    (hi : ∀ i ∈ S, ∀ j ∈ S, c i = c j → (P i).len = (P j).len →
      (∀ k, k ≤ (P i).len → (P i).atV k = (P j).atV k) → i = j) :
    ∑ i ∈ S, mean (weight fair) (event (E i)) ≤ (1/2)^t := by
  let H := fun i => newSigns (B.label (P i)) a b
  have he (i) (hi : i ∈ S) (x) (hx : E i x) : B.runs x d (P i) (P i).len :=
    (hm i hi).2.2.2.2.2 ▸ hr i hi x hx
  have hp (i) (hi : i ∈ S) (j) (hj : j ∈ S) (x y z)
      (hx : E i (mix (H i) x y)) (hx' : E j (mix (H j) x z)) :
      ∀ k, k ≤ b → (P i).atV k = (P j).atV k := by
    obtain ⟨pi,ni,fi,ui,vi,_⟩ := hm i hi
    obtain ⟨pj,nj,fj,uj,vj,_⟩ := hm j hj
    exact decode (C := C) hg pi pj (ni.trans nj.symm) (fi.trans fj.symm)
      (ui.trans uj.symm) (vi.trans vj.symm) (he _ hi _ hx) (he _ hj _ hx')
  refine group (H := H) (fun i h => (hm i h).1.win.fresh) ?_ ?_
  · intro i h j h' x y hx hx'
    obtain ⟨pi,ni,_,_,_,di⟩ := hm i h
    obtain ⟨pj,nj,_,_,_,dj⟩ := hm j h'
    exact hi i h j h' (di.trans dj.symm) (ni.trans nj.symm)
      (recover pi pj (ni.trans nj.symm) (hp i h j h' x y y hx hx')
        (he _ h _ hx) (he _ h' _ hx'))
  · intro i h j h' x y z hx hx'
    exact prescribed (hp i h j h' x y z hx hx') (hm i h).1.win.order.le
      (hm i h).1.win.last (hm j h').1.win.last (he _ h _ hx) (he _ h' _ hx')

end LinearArboricity.Terminal.Trace
