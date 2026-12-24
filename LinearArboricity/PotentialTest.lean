import LinearArboricity.RerootMass
import LinearArboricity.Repeated
import LinearArboricity.MeanProduct

/-! A group of witness requirements for one child of a split.
We include the factor σ' in each edge value. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Potential

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {U : Finset V}
    {x : V} {D : ℝ} {w : V → V → ℝ} {m s k g : ℕ}

open LocalLemma Real Sampling

variable {E : Finset (Sym2 V)} {a b t α p σ τ : ℝ}

noncomputable def value (B : ℝ) (f : Sym2 V → ℝ) (r : Record V) :=
  (∏ e ∈ r.2, f e) / B

def passes (G : SimpleGraph V) (E : Finset (Sym2 V)) (s g : ℕ)
    (B : ℝ) (f : Sym2 V → ℝ) : Prop :=
  ∀ x, (∑ r ∈ family G x s g E, value B f r) < 1

theorem family_sizes {r : Record V} (h : r ∈ family G x s g E) : r.2.card ≤ s*g :=
  (through_sizes (mem_filter.mp h).1).2

noncomputable local instance (priority := 2500) symDec : DecidableEq (Sym2 V) :=
  fun _ _ => Classical.propDecidable _

theorem expectation {A : Type*} [Fintype A] {q : Sym2 V → A → ℝ}
    (ht : ∀ j, ∑ y, q j y = 1) (f : Sym2 V → A → ℝ) (r : Record V) (B : ℝ) :
    mean (weight q) (fun u => value B (fun j => f j (u j)) r) =
      value B (fun j => mean (q j) (f j)) r := by
  simp only [value,div_eq_mul_inv,mean_mul]
  rw [mean_product ht f r.2]

set_option maxHeartbeats 260000 in
theorem test {A : Type*} [Fintype A] {q : Sym2 V → A → ℝ}
    (hq : ∀ j y, 0 ≤ q j y) (ht : ∀ j, ∑ y, q j y = 1)
    (f : Sym2 V → A → ℝ) (hf : ∀ j y, 0 ≤ f j y)
    (hb : 0 ≤ b) (hn : ((s*g : ℕ) : ℝ) ≤ t)
    (h : ∀ x, ∑ r ∈ family G x s g E, value b (fun j => mean (q j) (f j)) r ≤ a) :
    Batch q (fun u => passes G E s g b (fun j => f j (u j))) a (((s*g+1 : ℕ) : ℝ)*a) t := by
  let X (r : Record V) (u : Sym2 V → A) := value b (fun j => f j (u j)) r
  have hp (r u) : 0 ≤ X r u := by
    unfold X value
    exact div_nonneg (prod_nonneg fun j _ => hf j (u j)) hb
  have he (r) : mean (weight q) (X r) = value b (fun j => mean (q j) (f j)) r :=
    expectation ht f r b
  have hsum (x) : ∑ r ∈ family G x s g E, mean (weight q) (X r) ≤ a := by
    simp_rw [he]
    exact h x
  refine repeated (p := q) (I := Record V) (K := V) (a := a) (t := t)
    (b := ((s*g+1 : ℕ) : ℝ)*a) (fun x => family G x s g E) Prod.snd X hp ?_ hsum ?_
    (le_trans (Nat.cast_nonneg _) hn)
    ?_
  · intro r u v huv
    unfold X value
    rw [show (∏ j ∈ r.2, f j (u j)) = ∏ j ∈ r.2, f j (v j) from
      prod_congr rfl fun j hj => congrArg (f j) (huv j hj)]
  · have hm (r) : 0 ≤ mean (weight q) (X r) :=
      sum_nonneg fun u _ => mul_nonneg (prod_nonneg fun j _ => hq j (u j)) (hp r u)
    intro j
    refine le_trans ?_ (per_edge (G := G) (s := s) (g := g) (E := E)
      (fun r => mean (weight q) (X r)) hm hsum j)
    refine sum_le_sum fun y _ => sum_le_sum fun r _ => ?_
    by_cases hj : j ∈ r.2 <;> simp [hj]
  · intro x r hr
    exact le_trans (Nat.cast_le.mpr (family_sizes hr)) hn

end LinearArboricity.Potential
