import LinearArboricity.WaitingScoreSchedule

/-! The retained family scores and the large-expander side tests
can share one schedule. The supports may depend on the retained
set, which is chosen before the final signs. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Scores
open Fragments TagTest Project

universe u

variable {E : Type*} {V J B U A : Type u} [Fintype V] [Fintype B] [Fintype U]
    [Fintype J] [Fintype A] {T : J → B → V → Finset E}
    {S : Finset (B × V) → A → Finset E} {F : A → Finset J} {g : A → E → ℝ}
    {H t b : A → ℝ} {a D N n L : ℝ} {d K k : ℕ} {large : J → Prop}

structure Budget (T : J → B → V → Finset E) (large : J → Prop) (K d : ℕ)
    (S : Finset (B × V) → A → Finset E) (g : A → E → ℝ) (b : A → ℝ) where
  families : A → Finset J
  rate : A → ℝ
  scale : A → ℝ
  columns : ℝ
  base : ℝ
  cost : Cost ((d:ℝ)^K) columns base (allowance d / 8) (allowance d)
  support : ∀ Z i, ∀ e ∈ S Z i, ∃ j ∈ families i, e ∈ Fragments.tagsAt T j
  rows : ∀ j, ((univ.filter fun i => j ∈ families i).card : ℝ) ≤ columns
  unit : ∀ Z i, ∀ e ∈ S Z i, |g i e| ≤ 1
  nonneg : ∀ i, 0 ≤ scale i
  tail : ∀ Z i, rate i + (scale i)^2/8*((∑ j ∈ families i, lastCap d large j)*
    (S Z i).card) ≤ scale i*b i
  lower : ∀ i, base ≤ rate i
  width : ∀ Z i, 4*(1 + 2*(S Z i).card*allowance d) ≤ rate i

theorem Budget.admissible (h : Budget T large K d S g b) (hu : Distinct T) (k : ℕ)
    (U : Type u) [Fintype U] :
    Admissible T large d K k (fun Z => OK (S Z) g b) U := by
  intro Z Q name bit hl
  exact schedule hl hu bit h.cost (h.support Z) h.rows (h.unit Z) h.nonneg (h.tail Z)
    h.lower (h.width Z)

theorem none (T : J → B → V → Finset E) (large : J → Prop) (d K k : ℕ)
    (U : Type u) [Fintype U] : Admissible T large d K k (fun _ _ => True) U :=
  fun _ _ _ _ _ => checked_true d

end LinearArboricity.Terminal.Scores
