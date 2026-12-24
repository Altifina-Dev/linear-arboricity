import LinearArboricity.FullProtectStage
import LinearArboricity.FullWatch

/-! Propositions 9.2 and 9.11. The tests cover the original neighborhoods,
both sides of every waiting group, the protected sets saved so far,
and the two sides of the actual intermediate groups. -/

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
theorem division_all (params : Endgame.Parameters b) (s : Position b i.val)
    (ha : Watch b.d 5 A)
    (w : b.Walls)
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
        (∀ e, ∑ v ∈ c.X \ p.X, b.allTests w A e v ≤ 4/log b.d^3 * b.allBounds w A e) ∧
        Activated.Protected D p.X c F leaf ∧
        SideLoss D (Endgame.multiplicity p.labels.tags) (c.X \ p.X) b.d := by
  have h := b.guard_all w ha
  have hd : 2 ≤ b.d := by exact_mod_cast b.transfer.two
  have hm : Protect.Measures (b.allTests w A) (b.allBounds w A) (Endgame.power-1) b.d :=
    ⟨h.range,h.bound,h.large,fun v => (h.overlap v).trans
      (Nat.pow_le_pow_right (by omega) (by decide))⟩
  exact division_protected params s ha hm hδ hready hclear

end LinearArboricity.Channel
