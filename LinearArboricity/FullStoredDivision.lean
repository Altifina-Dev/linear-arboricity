import LinearArboricity.FullProtectStage
import LinearArboricity.FullWatchStored
import LinearArboricity.FullMarkedMain

/-! A stage retains the actual groups and colors and tests every stored
window, all waiting sets and both sides of each terminal group. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Terminal Terminal.Project
  Terminal.Links Terminal.Directions Terminal.Sequence Terminal.Free.Slots

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n m z c : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

open Sockets

variable {σ : Spec V} {S : Bag V}


def Refinement (σ : Spec V) (S : Bag V) (c : ColorsAt b i s A) : Prop :=
    let k := dyadicBelow (log b.w)
    ∃ (D : b.Tasks i) (r z : ℕ) (I U : Type u) (_ : Fintype I) (_ : Fintype U)
      (p : Activated b i s A D k r z I U) (R : I → Bag V),
      Located σ S R p.L (marks p.labels) k ∧
      (∀ j, Girth (p.L j) (blockSize b.d 1000)) ∧
      (∀ j, Windows (p.L j) p.S (blockSize b.d 500) 5) ∧
      ∃ (F : b.Ink i → Bag V) (leaf : b.Ink i → I),
        ExitReady c ∧ Located σ S F c.F (fun t v => ∑ j, (c.T j).tag t v) 1 ∧
        Endgame.Descent p.L p.labels.tags p.X R c F leaf k ∧
        Differences D (Turn.skew p.labels) c.T leaf b.d ∧
        (∀ e, ∑ v ∈ c.X \ p.X, b.storedTests b.walls A i s.F e v ≤
          4/log b.d^3 * b.storedBounds b.walls A i s.F e) ∧
        Activated.Protected D p.X c F leaf ∧
        SideLoss D (Endgame.multiplicity p.labels.tags) (c.X \ p.X) b.d

variable {c₀ : ColorsAt b i s A}

theorem Refinement.exit (h : Refinement σ S c₀) : ExitReady c₀ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,he,_⟩ := h
  exact he

theorem Refinement.placed (h : Refinement σ S c₀) : Placed σ S c₀ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,F,_,_,hf,_⟩ := h
  exact ⟨F,hf.toDistribution,hf.separate,hf.fits⟩

theorem refine_stage [Nonempty V] (params : Endgame.Parameters b) (s : Position b i.val)
    (ha : Watch b.d 5 A)
    {δ : ℝ} {u₀ : Dir V}
    (hδ : δ * Payment.sep b.w i.val ≤ 1/2)
    (hready : Sockets.Ready σ u₀ b.o δ (b.ks.get i) (b.E i) S)
    (hclear : ∀ e ∈ S, e ∉ b.G.edgeSet) :
    ∃ c : ColorsAt b i s A, Refinement σ S c := by
  obtain ⟨D,r,z,I,U,_,_,p,R,hR,hg,hw,c,F,leaf,h⟩ :=
    division_protected (i := i) params s ha (b.guard_stored b.walls ha i s.F s.ledger.degree)
      hδ hready hclear
  exact ⟨c,D,r,z,I,U,_,_,p,R,hR,hg,hw,F,leaf,h⟩

end LinearArboricity.Channel
