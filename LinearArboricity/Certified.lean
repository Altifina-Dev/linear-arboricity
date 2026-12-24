import LinearArboricity.Takes

/-! Composition of the fractional step with its induction
hypotheses. No orientation on a copy graph is part of the input. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential Scale

universe u

variable {V C : Type u} [Fintype V] [Fintype C] {G H : SimpleGraph V}
    {D K : ℕ} {a : V → V → ℕ} {E : Finset (Sym2 V)}
    {x y v : V} {e : Sym2 V}

variable {F : SimpleGraph C} {ι : C → V} {X : Finset V} {n : C → ℝ} {i j : C}

variable {P : Finset (Sym2 V)} {B : Finset ↥P} {z u : Sym2 V → Bool}
    {α : ℝ} {w : C → ℝ} {f : Sym2 V → ℝ}

variable {m k : ℝ} {g l : ℕ} {b : Bool} {Y : Finset (Sym2 V)}

def Certified (G H : SimpleGraph V) (D : ℕ) (a : V → V → ℕ)
    (E : Finset (Sym2 V)) (F : SimpleGraph C) (ι : C → V) (X : Finset V) (n : C → ℝ)
    (g l : ℕ) (m k α : ℝ) (B : Finset ↥P) : Prop :=
  ∃ f t, Values F ι B n α f t ∧
    ∀ Y b, Takes E Y B f b → Preserved G H D a E F ι X n g l m k α Y b

theorem Space.certified (h : Space G H D a E F ι X n)
    (d : Transfer.Large K D) (p : Pool.Large D)
    (hg : g ≤ girth D) (hm : 0 < m) (hk : 0 < k)
    (hl : 1/4 ≤ α) (hu : α ≤ 3/4) (hp : Allowed H E D g l m k)
    (hb : ∀ e ∈ E, e ∈ B.image Subtype.val → z e = true)
    (hz : Ordinary D n (atCopy F ι) (obstructed F ι X) (rows G H D a E) (chance D) z)
    (hs : Solution H D (excess D) g α (beta D l)
      (fun i => sigma D (l+1) m (share α i * k)) (pack G H D a E F ι X n) z B) :
    Certified G H D a E F ι X n g l m k α B := by
  obtain ⟨u,w,hs,hu',hc⟩ := hs
  obtain ⟨f,t,hf,ht⟩ := h.projection.values (n := n) (u := u) (w := w) (α := α) hb hc
  refine ⟨f,t,hf,fun Y b hy => ?_⟩
  have hh := hy.follows ht
  refine ⟨hp.next p d hg hm hk hl hu hs hy.subset
    (fun e he => ⟨hy.stays _ he,(hh _ he).2⟩),?_,?_⟩
  · intro j
    apply child_out (i := b) (u := u) d hl hu hz hu' j
    exact @Follows.inter V E z u b Y rankDec (outs G H D a j) hh
  · intro i
    apply child_block (i := b) (u := u) d hl hu hz hu' i
    · intro e he
      obtain ⟨ho,he'⟩ := mem_inter.mp he
      exact ⟨ho,(hh _ he').2⟩
    · apply le_trans (Nat.cast_le.mpr (card_le_card (obstructed_sub F ι X i)))
      rw [h.projection.card]
      exact h.real i

end LinearArboricity.Splitting
