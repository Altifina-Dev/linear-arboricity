import LinearArboricity.LabelCopies
import LinearArboricity.CopySpread
import LinearArboricity.FlexGraph
import LinearArboricity.RealSplit

/-! Deriving the hypotheses of the walk transfer from the real
incidences, the sparse orientations, and the first experiment. -/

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

variable {A : C → C → Sym2 V}

structure Copies (D : ℕ) (n : C → ℝ) (S T : C → Finset (Sym2 V))
    (R : I → Finset (Sym2 V)) (F : SimpleGraph C) (A : C → C → Sym2 V)
    (U : Finset C) : Prop where
  data : Data D n S T R
  names : Names F A S
  sparse : SparseCopies F n D
  upper : ∀ i, n i ≤ D
  few : ∀ i, ((T i).card : ℝ) ≤ n i/64
  blocked : ∀ i, ∀ j ∈ U, F.Adj i j → A i j ∈ T i

abbrev LargeWalk (D : ℕ) := Scale.Growth (40 * (20 * Transfer.r0 + 1000)) D

omit [Fintype V] in
theorem Copies.before (a : Copies D n S T R F A U) (d : Transfer.Large K D) (hw : LargeWalk D)
    (ho : Ordinary D n S T R (chance D) z)
    (hp : ∀ i ∉ U, ∀ j ∉ U, (selected F A z).Adj i j → A i j ∈ P) :
    Before (selected F A z) (flex n S z) D U (label F A P) := by
  have hf := a.names.flexible d a.data.large a.data.real ho
  have hd (i) : flex n S z i ≤ D :=
    (sub_le_self _ (Nat.cast_nonneg _)).trans (a.upper i)
  refine ⟨hf,fun i => Nat.cast_le.mp ((hf.degree i).trans (hd i)),?_,
    a.names.blocked d a.data.large a.data.real ho a.few a.blocked,
    (time_bound hw).1,a.names.label_ends a.data.copies,a.names.label_size a.data.copies,
    a.sparse.spread hw (selected_le F A z) hf (flex_lower d a.data.real ho) hd⟩
  intro i hi j hj he
  have hh : (selected F A z).Adj i j := of_not_not fun h => he (by simp [walk,h])
  exact ⟨⟨A i j,hp i hi j hj hh⟩,by simp [label,hh.1,hp i hi j hj hh]⟩

end LinearArboricity.Splitting
