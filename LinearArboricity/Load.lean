import LinearArboricity.Lists

/-! Table 1 of §12. Bound the total load by four counts, then truncate the
clean lists to the required maximum size. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Cycles

universe u

variable {V : Type u} [Fintype V] {n d : ℕ} {θ : ℝ} {L T : Fin n → SimpleGraph V}

inductive Kind where
  | large | small | stage | rest
  deriving DecidableEq

open Kind

def family (k : Fin n → Kind) (a : Kind) := univ.filter fun i => k i = a

noncomputable def contribution (L : Fin n → SimpleGraph V) (x : V)
    (k : Fin n → Kind) (a : Kind) : ℝ :=
  ∑ j ∈ family k a, ((L j).degree x : ℝ) / (L j).edgeFinset.card

theorem split_load (L : Fin n → SimpleGraph V) (x : V) (k : Fin n → Kind) :
    load L x = contribution L x k large + contribution L x k small +
      contribution L x k stage + contribution L x k rest := by
  unfold load contribution family
  simp only [sum_filter, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by cases k i <;> simp

/-- A row of the load table for the lists before truncation. -/
structure Row (L : Fin n → SimpleGraph V) (k : Fin n → Kind) (a : Kind)
    (bound size : ℝ) (d : ℕ) : Prop where
  positive : 0 < size
  threshold : log d ^ 201 ≤ size
  fits : size ≤ (d : ℝ) ^ 2
  length : ∀ i ∈ family k a, size ≤ ((L i).edgeFinset.card : ℝ)
  count : ∀ x, (∑ i ∈ family k a, ((L i).degree x : ℝ)) ≤ bound

variable {k : Fin n → Kind} {a : Kind} {bound size : ℝ}

structure Truncated (L T : Fin n → SimpleGraph V) (d : ℕ) : Prop where
  subset : ∀ i, T i ≤ L i
  card : ∀ i, (T i).edgeFinset.card = min (L i).edgeFinset.card (d ^ 2)

theorem truncate (L : Fin n → SimpleGraph V) (d : ℕ) :
    ∃ T, Truncated L T d := by
  have he (i) : ∃ S ⊆ (L i).edgeFinset, S.card = min (L i).edgeFinset.card (d ^ 2) :=
    exists_subset_card_eq (min_le_left _ _)
  choose S hs hc using he
  let T (i) := fromEdgeSet (S i : Set (Sym2 V))
  have sub (i) : (S i : Set (Sym2 V)) ⊆ (L i).edgeSet :=
    fun _ h => mem_edgeFinset.mp (hs i h)
  have ht (i) : T i ≤ L i := by
    intro x y he
    exact sub i he.1
  refine ⟨T, ht, fun i => ?_⟩
  have eq : ∀ H : SimpleGraph V, H = T i → H.edgeFinset = S i := by
    intro H h
    ext e
    rw [mem_edgeFinset, h]
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [show (T i).edgeSet = _ from edgeSet_fromEdgeSet (S i : Set (Sym2 V))] at hx
      exact hx.1
    · have orig := sub i hx
      unfold T
      rw [edgeSet_fromEdgeSet]
      exact ⟨hx, (L i).not_isDiag_of_mem_edgeSet orig⟩
  rw [eq (T i) rfl, hc]

theorem Row.after (h : Row L k a bound size d) (ht : Truncated L T d)
    {i : Fin n} (hi : i ∈ family k a) :
    size ≤ ((T i).edgeFinset.card : ℝ) := by
  rw [ht.card, Nat.cast_min, Nat.cast_pow]
  exact le_min (h.length i hi) h.fits

theorem Row.estimate (h : Row L k a bound size d) (ht : Truncated L T d)
    (x : V) : contribution T x k a ≤ bound / size := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (h.count x) h.positive.le)
  rw [div_eq_mul_inv, sum_mul]
  simp only [← div_eq_mul_inv]
  refine sum_le_sum fun i hi => div_le_div₀ (by positivity) ?_ h.positive (h.after ht hi)
  exact_mod_cast degree_le_of_le (v := x) (ht.subset i)

end LinearArboricity.Cycles
