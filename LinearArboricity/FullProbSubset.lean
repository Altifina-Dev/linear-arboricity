import LinearArboricity.FullProbSetMoment
import LinearArboricity.FullProbChernoff
import LinearArboricity.FullProbConcrete

/-! The fixed-size sampling case, including k = 0 and k = |Ω|. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.FullProb

open LocalLemma Sampling

/-- Lemma 3.4 for the size of the intersection of S with a uniform k-set. -/
theorem subset_chernoff {Ω : Type*} [Fintype Ω] (S : Finset Ω) {k : ℕ} {t s : ℝ}
    (hk : k ≤ Fintype.card Ω) (ht : 0 < t) (hs : average (lot Ω k) (size S) < s) :
    let X := fun U => ((S ∩ U).card:ℝ)
    let w := onSet (lot Ω k)
    let m := mean w X
    prob w (fun x => t ≤ |X x-m|) ≤ 2*exp (-(t^2)/(2*m+t)) ∧
    prob w (fun x => s ≤ X x) ≤ (exp 1*m/s)^s := by
  let P := Inputs.single Unit (onSet_nonneg _) (onSet_total (lot_nonempty hk))
  have hr (f : Finset Ω → ℝ) : P.rv {()} f := fun h => (singleton_ne_empty _ h).elim
  have hn (U) : 0 ≤ size S U := Nat.cast_nonneg _
  have hm : P.PoissonBound {()} (size S) := fun z => ⟨hr _,set_moment hk z S⟩
  exact ⟨P.close_tail (hr _) hn hm ht,P.far_tail (hr _) hn hm hs⟩

end LinearArboricity.FullProb
