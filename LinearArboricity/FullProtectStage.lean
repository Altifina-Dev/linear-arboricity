import LinearArboricity.FullProtectTerminal
import LinearArboricity.FullProtectParent
import LinearArboricity.FullScopeStage

/-! The two propositions together, now with arbitrary additional
measures at the terminal split and exact side loss. -/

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


variable [Nonempty V]

/-- Every group in the chosen division is represented by its
position in the activation record. For any such record the same parent
map works in the conservation and side-difference bounds. -/
theorem division_protected (params : Endgame.Parameters b) (s : Position b i.val)
    (ha : Watch b.d 5 A)
    {E : Type*} [Fintype E] {μ : E → V → ℝ} {M : E → ℝ}
    (hμ : Protect.Measures μ M (Endgame.power-1) b.d)
    {δ : ℝ} {u₀ : Dir V}
    (hδ : δ * Payment.sep b.w i.val ≤ 1/2)
    (hready : Sockets.Ready σ u₀ b.o δ (b.ks.get i) (b.E i) S)
    (hclear : ∀ e ∈ S, e ∉ b.G.edgeSet) :
    let k := dyadicBelow (log b.w)
    ∃ (D : b.Tasks i) (r z : ℕ) (I U : Type u) (_ : Fintype I) (_ : Fintype U)
      (p : Activated b i s A D k r z I U) (R : I → Bag V),
      Located σ S R p.L (marks p.labels) k ∧
      (∀ j, Girth (p.L j) (blockSize b.d 1000)) ∧
      (∀ j, Windows (p.L j) p.S (blockSize b.d 500) 5) ∧
      ∃ (c : ColorsAt b i s A) (F : b.Ink i → Bag V) (leaf : b.Ink i → I),
        ExitReady c ∧ Located σ S F c.F (fun t v => ∑ j, (c.T j).tag t v) 1 ∧
        Endgame.Descent p.L p.labels.tags p.X R c F leaf k ∧
        Differences D (Turn.skew p.labels) c.T leaf b.d ∧
        (∀ e, ∑ v ∈ c.X \ p.X, μ e v ≤ 4/log b.d^3 * M e) ∧
        Activated.Protected D p.X c F leaf ∧
        SideLoss D (Endgame.multiplicity p.labels.tags) (c.X \ p.X) b.d := by
  obtain ⟨D,r,z,I,U,_,_,p,R,hR⟩ := Sockets.Line.groups params s ha hδ hready hclear
  obtain ⟨hx,hy⟩ := dyadic_bounds b.scales.one
  have hl : log b.w/2 ≤ dyadicBelow (log b.w) := by linarith only [hy]
  have hu : (dyadicBelow (log b.w):ℝ) ≤ 2*log b.w := by linarith only [hx,b.scales.one]
  have hk : 2 ≤ dyadicBelow (log b.w) := le_trans (by decide) (params.reserve hl hu).lower
  obtain ⟨t,F,leaf,exit,hf,hd,hs,cost,hp⟩ :=
    p.final_split_with hμ params ⟨_,rfl⟩ hk hR
  exact ⟨D,r,z,I,U,_,_,p,R,hR,p.girth,p.windows,t,F,leaf,exit,hf,hd,hs,cost,hp,hp.parents hd⟩

end LinearArboricity.Channel
