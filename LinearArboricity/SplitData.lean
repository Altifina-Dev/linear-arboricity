import LinearArboricity.CountGoal

/-! Ordinary requirements of a level, excluding the smoothed errors.
The sets S and T are the incident real edges and the edges joining
blocked copies. R contains the outgoing sets in the fixed balls. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential

universe u

variable {V J I : Type u} [Fintype V] [Fintype J] [Fintype I] {F : SimpleGraph V}
    {h n : V → ℝ} {S : V → Finset J} {R : I → Finset J} {D K : ℕ} {a c x : ℝ}

variable {T : V → Finset J}

noncomputable def orientCap (D : ℕ) := exp (log D ^ 40)

structure Data (D : ℕ) (n : V → ℝ) (S T : V → Finset J) (R : I → Finset J) : Prop where
  large : ∀ y, log D ^ 1100 ≤ n y
  real : ∀ y, ((S y).card : ℝ) ≤ n y
  copies : Counts D S 2
  blocked : ∀ y, T y ⊆ S y
  balls : Counts D R (orientCap D)

def Ordinary (D : ℕ) (n : V → ℝ) (S T : V → Finset J) (R : I → Finset J)
    (p : ℝ) (z : J → Bool) : Prop :=
  (Deviations p S (fun y => copyMargin (log D) (n y)) z ∧
   Deviations p T (fun y => copyMargin (log D) (n y)) z) ∧
    Deviations p R (fun i => orientMargin (log D) (R i).card) z

omit [Fintype J] in
theorem Data.goal (q : Data D n S T R) (g : Transfer.Large K D) (p : ℝ) :
    Goal (log D) p (Ordinary D n S T R p) (2+2+orientCap D) :=
  ((q.copies.degree g p q.large q.real).and
    ((q.copies.restrict q.blocked).degree g p q.large
      (fun y => (Nat.cast_le.mpr (card_le_card (q.blocked y))).trans (q.real y)))).and
    (q.balls.outward g p)

noncomputable def assigned {A : Type u} (R : A → Finset J) (z : J → Bool) (x : A) :=
  (R x).filter (fun j => z j = false)

omit [Fintype J] in
theorem Data.assigned_data (q : Data D n S T R) (z : J → Bool) :
    Data D n (assigned S z) (assigned T z) (assigned R z) :=
  ⟨q.large,fun y => (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (q.real y),
    q.copies.restrict (fun _ => filter_subset _ _),
    fun y => filter_subset_filter _ (q.blocked y),
    q.balls.restrict (fun _ => filter_subset _ _)⟩

noncomputable def flex (n : V → ℝ) (S : V → Finset J) (z : J → Bool) (y : V) :=
  n y - ((assigned S z y).card : ℝ)

omit [Fintype J] in
theorem Data.pairs (q : Data D n S T R) (z : J → Bool) (j : J) :
    (sites (assigned S z) j).card ≤ 2 := by
  exact_mod_cast (q.assigned_data z).copies.overlap j

omit [Fintype J] in
theorem Data.errors (q : Data D n S T R) (z : J → Bool) {U : Finset V}
    {Z : Type*} {P : Finset (Sym2 Z)} {L : V → V → Option ↥P}
    (b : Before F h D U L) : ErrorRows F h (assigned S z) D :=
  ⟨b.flex,b.spread,b.degree,(q.assigned_data z).copies.size,q.pairs z⟩

end LinearArboricity.Splitting
