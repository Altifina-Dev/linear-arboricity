import LinearArboricity.ChannelChoose

/-! A simultaneous split after the two experiments. The independent
choice on the fragments does not alter any of the prescribed edges. -/

open Finset
open scoped Classical

namespace LinearArboricity.Channel
open Balance Splitting Signs

universe u

variable {V J I U C : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    [Fintype C]

variable (l : Labels U J I V) (a : I → Bool → Sym2 V → V × C)
    {A : I → Finset (Sym2 V)} {f : I → Sym2 V → ℝ}

variable {l a} {z : Arc V I U → ℤ} {B : Node V J I C → ℤ}

variable {T E : I → Finset (Sym2 V)} {o : I → V → V → Bool}
    {M : Finset (Sym2 V)} {c : I → V → V → C}
    {k : ℕ}

open Potential
open Payment Fragments Scale

variable {d K n : ℕ} {D : J → Task V K} {q t : ℝ} {X : Finset V}

open SimpleGraph

variable {G H : SimpleGraph V} {R : Finset V} {r : V → V → ℕ} {P : Finset (Sym2 V)}
    {Z : Finset ↥P} {g y : ℕ} {m : ℝ}

structure Split (G H : SimpleGraph V) (R X : Finset V) (r : V → V → ℕ)
    (T E : I → Finset (Sym2 V)) (o : I → V → V → Bool) (c : I → V → V → C)
    (D : J → Task V K) (l : Labels U J I V) (q t m : ℝ) (d k n g y : ℕ)
    (Z : Finset ↥P) (Y : I × Bool → Finset (Sym2 V)) (w : U → Bool) : Prop where
  tags : CheckedTags D l X q t (2*k) d n w
  capacity : Fits (l.branch w) Y (o ∘ Prod.fst) k
  divides : ∀ i, Divide (T i \ Z.image Subtype.val) (fun b => Y (i,b))
  edges : ∀ i b, Allocated (T i) (E i) (Z.image Subtype.val) (o i) (c i)
    (1/2) (Y (i,b)) b k
  preserved : ∀ i b, Preserved G H d r (E i) (lifted R (o i) H (E i))
    original X (kernelDegree R (o i) H (E i)) g y m (2*k) (1/2)
      (Y (i,b) ∩ E i) b

theorem certified (h : Subjects D d q t) (hk : 1 ≤ k)
    (hc : Fintype.card I * (2*(k:ℝ)) = K)
    (hr : Room (pile l) D (2*k))
    (hw : ∀ i j, ∑ v, ((pile l j i v).card : ℝ) ≤ 4*(2*k)*Body.weight d (D j).J)
    (hn : (n : ℝ) ≤ L2 d^25) (hs : ∀ i, E i ⊆ T i)
    (hq : Fits l T o (2*k)) (ho : ∀ i, DirectedSet (T i) (o i))
    (he : ∀ i, E i ⊆ kernelSet H R)
    (hz : ∀ i, Certified G H d r (E i) (lifted R (o i) H (E i))
      original X (kernelDegree R (o i) H (E i)) g y m (2*k) (1/2) Z)
    (hm : ∀ i e, e ∈ T i → e ∈ Z.image Subtype.val → e ∈ E i) (c : I → V → V → C) :
    ∃ Y w, Split G H R X r T E o c D l q t m d k n g y Z Y w := by
  unfold Certified at hz
  choose f u hf hu using hz
  have hh (i : I) := flow_of_values (he i) ((ho i).sub (hs i))
    (show (0:ℝ) ≤ 1/2 ∧ 1/2 ≤ 1 by norm_num) (hf i)
  obtain ⟨Y,w,hw',hy,ha⟩ := choose h hk hc X hr hw hn hs hq hh hm c
  refine ⟨Y,w,hw',hy,fun i => (ha i).1,?_,?_⟩
  · intro i b
    obtain ⟨_,_,hb⟩ := (ha i).2
    exact (hb b).2
  · intro i b
    obtain ⟨z,hd,hz⟩ := (ha i).2
    rw [(hz b).1]
    exact hu i _ b (takes_of_decides hd b)

end LinearArboricity.Channel
