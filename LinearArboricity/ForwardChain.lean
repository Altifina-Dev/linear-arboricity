import LinearArboricity.PaymentBranch
import LinearArboricity.ForwardSteps

/-! The forward positions of each coarse group. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Coarse
open Splitting Potential Scale

universe u

variable {V : Type u} [Fintype V] {d k r l u : ℕ} {m α : ℝ} {M G H L W : SimpleGraph V}
    {X U Z : Finset V} {P : Finset (SimpleGraph V)} {o : V → V → Bool}
    {T E Y S : Finset (Sym2 V)} {rank : V → ℕ} {a : V → V → ℕ}
    {x y : V} {i j b : Bool} {e : Sym2 V}
    {A : Type*} [Fintype A] {μ : A → V → ℝ} {N : A → ℝ}
    {B : Finset ↥S} {F : Bool → Finset (Sym2 V)}
    {s : ℕ} {ks : List ℕ} {R : Finset (Sym2 V)} {J : Fin ks.length → Finset (Sym2 V)}
    {L' M' : SimpleGraph V} {X' : Finset V}

omit [Fintype A]

def Front (H : SimpleGraph V) (U : Finset V) (rank : V → ℕ) (d k : ℕ)
    (T E : Finset (Sym2 V)) :=
  ∀ x ∉ U, ((ahead (portion H (T \ E)) univ rank x).card:ℝ) ≤
    3/L2 d * k + 16

lemma Front.step (h : Front H U rank d k T E) (hb : Body.Bundle W d P H)
    (ht : T ⊆ edgeList W) (ho : DirectedSet T o)
    (ha : Allocated T E S o (tagCat P (flags rank) X) α Y j l)
    (hc : (l:ℝ) = share α j * k)
    (hl : 1/4 ≤ share α j) (hu : share α j ≤ 3/4) :
    Front H U rank d l Y (Y ∩ E) := by
  intro x hx
  have hh := ahead_step hb ht ho ha x
  have hp := mul_le_mul_of_nonneg_left (h x hx) ((by norm_num : (0:ℝ) ≤ 1/4).trans hl)
  rw [hc]
  linarith only [hh,hp,hu]

lemma fronts (h : Splitting.History G H U d m a o (tagCat P (flags rank)) μ N
    L M X l k ks s T E L' M' X' R J)
    (hb : Body.Bundle W d P H) (ht : T ⊆ edgeList W) (hx : Front H U rank d k T E)
    (he : E = T ∩ kernelSet H U) :
    Front H U rank d s R (R ∩ kernelSet H U) ∧
      ∀ j, Front H U rank d (ks.get j) (J j) (J j ∩ kernelSet H U) := by
  induction h with
  | stop => exact ⟨he ▸ hx,fun j => Fin.elim0 j⟩
  | @step L M X l k u ks s T E S B Y L' M' X' R J hs h hm div group tail ih =>
    have hu (j : Bool) : Y j ⊆ T := (div.counts j).subset.trans sdiff_subset
    have hk (j : Bool) : Y j ∩ E = Y j ∩ kernelSet H U := by
      rw [he, ← inter_assoc, inter_eq_left.mpr (hu j)]
    have hf (j : Bool) := hx.step hb ht h.directed (div.counts j)
      ((cost_share hs).2.2.2 j) (costs_bounds hs j).1 (costs_bounds hs j).2
    obtain ⟨h0,h1⟩ := ih ((hu false).trans ht) (hf false) (hk false)
    refine ⟨h0,?_⟩
    intro j
    cases j using Fin.cases with
    | zero =>
      have hh := hf true
      rw [hk] at hh
      exact hh
    | succ j => exact h1 j

end LinearArboricity.Payment.Coarse
