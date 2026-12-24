import LinearArboricity.Fractional
import LinearArboricity.LabelSupport
import LinearArboricity.JoinTests

/-! Groups split at the same time. Copies and tests have common
index types. Edge sets of distinct groups are disjoint. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential Transfer Protect

universe u

variable {V C I : Type u} [Fintype V] [Fintype C] [Fintype I] {G : SimpleGraph V}
    {α σ b : ℝ} {τ : Bool → ℝ} {D K s g : ℕ} {P : Finset (Sym2 V)}
    {H M G₀ : SimpleGraph V} {X : Finset V} {J : Type*} [Fintype J] {μ : J → V → ℝ}
    {w : J → ℝ} {Z : Type*} [Fintype Z]

structure Group (V C I : Type u) where
  E : Finset (Sym2 V)
  n : C → ℝ
  S : C → Finset (Sym2 V)
  T : C → Finset (Sym2 V)
  R : I → Finset (Sym2 V)
  F : SimpleGraph C
  A : C → C → Sym2 V
  U : Finset C

structure Ready (G G₀ M : SimpleGraph V) (X : Finset V) (D s g : ℕ)
    (α b σ : ℝ) (τ : Bool → ℝ) (q : Group V C I) : Prop where
  parent : Parent G q.E s g (log D) α (chance D) b σ τ
  copies : Copies D q.n q.S q.T q.R q.F q.A q.U
  link : Realizes q.F q.A q.E q.U X
  outside : ∀ e ∈ q.E, e ∈ G₀.edgeSet ∧ e ∉ M.edgeSet

variable {q : Z → Group V C I} {z : Z → Sym2 V → Bool}

noncomputable def candidates (q : Z → Group V C I) (z : Z → Sym2 V → Bool) (X : Finset V) :=
  univ.biUnion fun i => eligible (q i).E (z i) X

omit [Fintype C] [Fintype I] in
theorem candidates_move (r : Transfer.Receiver G₀ H M X) (hd : ∀ i, G₀.degree i ≤ D)
    (a : ∀ i, ∀ e ∈ (q i).E, e ∈ G₀.edgeSet ∧ e ∉ M.edgeSet) :
    Eligible G₀ M (candidates q z X) D := by
  refine ⟨hd,r.matching,?_,?_,?_⟩
  · intro e he
    obtain ⟨i,_,hh⟩ := mem_biUnion.mp he
    exact (can_move r hd (a i)).sub e hh
  · intro e he
    obtain ⟨i,_,hh⟩ := mem_biUnion.mp he
    exact (can_move r hd (a i)).clean e hh
  · intro e he
    obtain ⟨i,_,hh⟩ := mem_biUnion.mp he
    exact (can_move r hd (a i)).free e hh

noncomputable def trial (q : Group V C I) (z : Sym2 V → Bool) (D : ℕ)
    (P : Finset (Sym2 V)) :=
  tests (selected q.F q.A z) (flex q.n q.S z) D (label q.F q.A P)

def Prepared (q : Group V C I) (z : Sym2 V → Bool) (D : ℕ) (P : Finset (Sym2 V)) : Prop :=
  Before (selected q.F q.A z) (flex q.n q.S z) D q.U (label q.F q.A P)

theorem Ready.prepare (a : ∀ i, Ready G G₀ M X D s g α b σ τ (q i))
    (d : Transfer.Large K D) (hw : LargeWalk D)
    (ho : ∀ i, Ordinary D (q i).n (q i).S (q i).T (q i).R (chance D) (z i)) (i : Z) :
    Prepared (q i) (z i) D (candidates q z X) := by
  apply (a i).copies.before d hw (ho i)
  intro x hx y hy he
  exact mem_biUnion.mpr ⟨i,mem_univ _,(a i).link.full x hx y hy he⟩

end LinearArboricity.Splitting
