import LinearArboricity.CopyGraph
import LinearArboricity.WalkTransfer

/-! The eligible set consists of the flexible kernel edges with
both ends still covered by the matching. -/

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

variable {H M : SimpleGraph V} {X : Finset V} {A : C → C → Sym2 V}

noncomputable def eligible (E : Finset (Sym2 V)) (z : Sym2 V → Bool) (X : Finset V) :=
  E.filter fun e => z e ∧ ∀ x ∈ e, x ∉ X

def Realizes (F : SimpleGraph C) (A : C → C → Sym2 V) (E : Finset (Sym2 V))
    (U : Finset C) (X : Finset V) : Prop :=
  ∃ project : C → V, (∀ i, i ∈ U ↔ project i ∈ X) ∧
    (∀ i j, F.Adj i j → A i j = s(project i,project j) ∧ A i j ∈ E) ∧
    ∀ e ∈ E, ∃ i j, F.Adj i j ∧ A i j = e

omit [Fintype C] in
theorem Realizes.full (h : Realizes F A E U X) :
    ∀ i ∉ U, ∀ j ∉ U, (selected F A z).Adj i j → A i j ∈ eligible E z X := by
  obtain ⟨project,hb,hs,_⟩ := h
  intro i hi j hj he
  obtain ⟨ha,hh⟩ := hs i j he.1
  refine mem_filter.mpr ⟨hh,he.2.1,?_⟩
  rw [ha]
  intro y hy
  rcases Sym2.mem_iff.mp hy with rfl | rfl
  · exact fun h => hi ((hb i).mpr h)
  · exact fun h => hj ((hb j).mpr h)

theorem can_move (r : Transfer.Receiver G H M X) (hd : ∀ i, G.degree i ≤ D)
    (hs : ∀ e ∈ E, e ∈ G.edgeSet ∧ e ∉ M.edgeSet) :
    Transfer.Eligible G M (eligible E z X) D :=
  ⟨hd,r.matching,fun e he => (hs e (mem_filter.mp he).1).1,
    fun _ he i hi => (r.clear i).mpr ((mem_filter.mp he).2.2 i hi),
    fun e he => (hs e (mem_filter.mp he).1).2⟩

end LinearArboricity.Splitting
