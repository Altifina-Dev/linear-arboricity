import LinearArboricity.EligibleEdges
import LinearArboricity.CopyInputs

/-! One round of §9.2.2, including both random choices, the intervening
transfer, the protected measures, and exact fractional degrees. The
ambient graph for the witness tests may be a proper subgraph of G₀. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential

universe u

variable {V C I : Type u} [Fintype V] [Fintype C] [Fintype I] {G : SimpleGraph V}
    {α σ b : ℝ} {τ : Bool → ℝ} {D K s g : ℕ} {S T : C → Finset (Sym2 V)}
    {n : C → ℝ} {R : I → Finset (Sym2 V)} {E P : Finset (Sym2 V)}
    {F : SimpleGraph C} {U : Finset C} {L : C → C → Option ↥P}
    {z : Sym2 V → Bool}

open Transfer Protect

variable {A : C → C → Sym2 V} {H M G₀ : SimpleGraph V} {X : Finset V}
    {J : Type*} [Fintype J] {μ : J → V → ℝ} {w : J → ℝ}

theorem fractional (p : Parent G E s g (log D) α (chance D) b σ τ)
    (a : Copies D n S T R F A U) (d : Transfer.Large K D) (hw : LargeWalk D)
    (lo : 1/4 ≤ α) (hi : α ≤ 3/4)
    (r : Transfer.Receiver G₀ H M X) (hd : ∀ i, G₀.degree i ≤ D)
    (hs : ∀ e ∈ E, e ∈ G₀.edgeSet ∧ e ∉ M.edgeSet)
    (link : Realizes F A E U X) (hm : Measures μ w K D) :
    ∃ (z : Sym2 V → Bool) (B : Finset ↥(eligible E z X))
      (u : Sym2 V → Bool) (f : C → ℝ),
      Ordinary D n S T R (chance D) z ∧
      Transfer.Receiver G₀ (enlarge H M B) (remain M B) (X ∪ Transfer.blocked M B) ∧
      Disjoint X (Transfer.blocked M B) ∧
      (∀ j, ∑ v ∈ Transfer.blocked M B, μ j v ≤ 2 / log D ^ 3 * w j) ∧
      (∀ e ∈ B, ∀ e' ∈ B, e' ∈ near G₀ (eligible E z X) e → e' = e) ∧
      Second G E (B.image Subtype.val) s g (log D) b τ z u ∧
      Ordinary D n (assigned S z) (assigned T z) (assigned R z) α u ∧
      Correct (after (selected F A z) (label F A (eligible E z X)) B) n (flex n S z)
        (fun y => hits (assigned S z y) u true) α f := by
  obtain ⟨z,hz,ho⟩ := p.select a.data d
  have hf := a.before d hw ho link.full
  obtain ⟨_,B,_,hb,hr,hx,ht,_,hl⟩ := hf.transfer d r (can_move r hd hs) hm
  obtain ⟨u,f,hu,hu',hc⟩ := p.complete a.data d lo hi hz ho hf B hl
  exact ⟨z,B,u,f,ho,hr,hx,ht,hb.separate,hu,hu',hc⟩

end LinearArboricity.Splitting
