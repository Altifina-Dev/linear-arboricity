import LinearArboricity.ClusterConflicts
import LinearArboricity.Representatives

/-! The simultaneous choice after maximal exchanges in Step 3 of v44 §2.4. -/

open scoped Classical
open Finset

namespace LinearArboricity.Cluster

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {d q : ℕ} {θ γ ρ : ℝ}
  {S R : Finset (Pair V)} {D : Pair V → Finset V} {s : Pair V → ℕ}
  {M : Pair V → V → Finset V} {F : Fin q → SimpleGraph V} {r : Fin q}

theorem AfterExchanges.choose (a : AfterExchanges G S d θ γ D s M R F r)
    (h : Scales θ γ ρ d) (hg : 2000000 * γ ≤ θ ^ 2)
    (hs : Selection G d θ (θ / 2) ρ S) (ht : Stuck F (remaining G S d D M R F r)) :
    ∃ B, Chosen G S d D M R F r B ∧ ∀ P, GroupSize B P = Quota G S R d F P := by
  have hh : 120000 * γ ^ 2 ≤ θ ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_right h.small h.positive.le, hg, h.positive]
  exact representatives a h hg (remaining G S d D M R F r)
    (fun _ he => mem_remaining.mp he) (fun _ hp hd => a.count h hh hp hd)
    (fun _ he => a.conflict h hs ht he)

end LinearArboricity.Cluster
