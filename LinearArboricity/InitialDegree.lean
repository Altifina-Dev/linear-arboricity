import LinearArboricity.Classify
import LinearArboricity.InitialRoom

/-! Initial lower and upper bounds on the number of kernel positions
at a copy. We use a single kernel category for the first orientation. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Signs

universe u v
variable {V : Type u} {C : Type v} [Fintype V] [Fintype C]
    {G H : SimpleGraph V} {k d : ℕ} {x y : V} {c : C} {cat : V → V → C}

variable {U : Finset V} {E : Finset (Sym2 V)} {o : V → V → Bool}

open Scale Potential

variable {B N : SimpleGraph V} {A : Finset (Finset V)} {X : Finset V} {q K : ℕ}
    {a : V → V → ℕ} {r : V → ℕ} {W : SimpleGraph V}

noncomputable def initialGraph (H : SimpleGraph V) (U : Finset V)
    (b : Full (endsOf W) q → Bool) :=
  lifted U (side (fun e => b (.inl e))) H (kernelSet H U)

variable {b : Full (endsOf W) q → Bool}

omit [Fintype C] in
theorem split_kernel (hh : H ≤ W)
    (hb : Oriented (endsOf W) q (kind W (classify H U cat)) b) (i : Copy U) :
    2 * (initialGraph H U b).degree i ≤ degIn H U (original i) + 1 ∧
    degIn H U (original i) ≤ 2 * (initialGraph H U b).degree i + 1 := by
  have he := hb.split (original i) none i.2
  rw [position_count,degree_kind] at he
  have hu := classify_none (x := original i) hh i.1.property cat
  unfold initialGraph
  rw [lifted_degree hh cat]
  unfold degIn
  rw [← hu]
  convert he using 5
  all_goals first | exact Subsingleton.elim _ _ | congr 1

omit [Fintype C] in
theorem initial_bounds (hh : H ≤ W)
    (hb : Oriented (endsOf W) q (kind W (classify H U cat)) b)
    (hg : G.IsRegularOfDegree d) (hs : H ≤ G)
    (hk : Kernel H univ U r (d / L2 d)) (i : Copy U) :
    (d : ℝ)/L2 d ≤ 2 * ((initialGraph H U b).degree i : ℝ) + 1 ∧
      (initialGraph H U b).degree i ≤ d := by
  obtain ⟨hl,hu⟩ := split_kernel hh hb i
  constructor
  · apply (hk.high (original i) i.1.property).trans
    exact_mod_cast hu
  · have he : degIn H U (original i) ≤ H.degree (original i) := card_le_card inter_subset_left
    have hh' : H.degree (original i) ≤ d := (degree_le_of_le hs).trans (hg _).le
    omega

end LinearArboricity.Splitting
