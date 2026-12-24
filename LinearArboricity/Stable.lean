import LinearArboricity.BlockedGain
import LinearArboricity.ForwardStart

/-! The estimates maintained on a group above the cycle threshold. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel
open Potential Splitting

universe u v
variable {V : Type u} [Fintype V] {C : Type v} [Fintype C]
    {G H : SimpleGraph V} {U X : Finset V} {o : V → V → Bool}
    {T E Y M : Finset (Sym2 V)} {c : V → V → C} {e : Sym2 V}
    {i j : Bool} {x y : V} {k d K : ℕ}

variable {b : Sym2 V → Bool} {α : ℝ} {f : Sym2 V → ℝ} {p : C}

variable {P : Finset (Sym2 V)} {B : Finset ↥P} {a : V → V → ℕ}
    {m : ℝ} {g l : ℕ} {cost : Bool → ℕ}

open Transfer Protect Signs Scale

variable {L N : SimpleGraph V} {J : Type*} [Fintype J] {μ : J → V → ℝ} {w : J → ℝ}
    {r : V → ℕ} {u : ℕ} {Z : Bool → Finset (Sym2 V)}

open Real

variable {δ : ℝ}

open Payment.Coarse

variable {P₀ : Finset (SimpleGraph V)} {W : SimpleGraph V} {ε : ℝ}

variable {f₀ : V → ℕ}

structure Stable (G H W N : SimpleGraph V) (U X : Finset V) (d k l : ℕ) (m δ ε : ℝ)
    (a : V → V → ℕ) (f₀ : V → ℕ) (o : V → V → Bool) (T : Finset (Sym2 V)) : Prop where
  graph : T ⊆ edgeList W
  real : T ⊆ edgeList H
  main : Steady G H N U X d k l m δ a o T (T ∩ kernelSet H U)
  inner : Bound H (T ∩ kernelSet H U) X d k l ε
  outer : Bound H (T \ (T ∩ kernelSet H U)) X d k l ε
  front : Front H U f₀ d k T (T ∩ kernelSet H U)

theorem Stable.child (h : Stable G H W N U X d (2*k) l m δ ε a f₀ o T)
    (r : Ranks G H d a) (hp : Pool.Large d) (hd : Transfer.Large K d)
    (hj : (l : ℝ) ≤ 10*log d) (hk : L2 d ^ 2 / 2 ≤ ((2*k:ℕ) : ℝ))
    (hδ : 0 ≤ δ) (hd' : δ + Splitting.toll d l ≤ 1) (hn : N ≤ G)
    (hel : Eligible G N P d) (hz : Round G N P (fun _ : Empty => fun _ => 0) ∅ d B)
    (hw : Body.Bundle W d P₀ H) (hk' : log d^2 ≤ (k:ℝ))
    (ha : Allocated T (T ∩ kernelSet H U) (B.image Subtype.val) o
      (tagCat P₀ (flags f₀) X) (1/2) Y j k)
    (hb : let E := T ∩ kernelSet H U
      Preserved G H d a E (lifted U o H E) original X (kernelDegree U o H E)
        (girth d) l m ((2*k:ℕ):ℝ) (1/2) (Y ∩ E) j) :
    Stable G H W (remain N B) U (X ∪ Transfer.blocked N B) d k (l+1)
      m δ ε a f₀ o Y := by
  have ht := ha.subset.trans sdiff_subset
  have he : Y ∩ (T ∩ kernelSet H U) = Y ∩ kernelSet H U := by
    rw [← inter_assoc,inter_eq_left.mpr ht]
  have hs := h.main.child r hp hd hj hk hδ hd' hn hel hz ha hb
  have hi := Bound.inner h.main r hn hel hz hb hd.pos h.inner hk'
  have ho := Bound.outer h.main r hn hel hz hw h.graph ha hd.pos h.outer hk'
  have hf := h.front.step hw h.graph h.main.directed ha
    (by cases j <;> norm_num [share,Sampling.coin] <;> ring)
    (by cases j <;> norm_num [share,Sampling.coin])
    (by cases j <;> norm_num [share,Sampling.coin])
  rw [he] at hs hi ho hf
  exact ⟨ht.trans h.graph,ht.trans h.real,hs,hi,ho,hf⟩

end LinearArboricity.Channel
