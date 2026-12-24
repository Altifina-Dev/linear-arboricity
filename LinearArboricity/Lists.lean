import LinearArboricity.Restriction
import Mathlib.Tactic.FieldSimp

/-! The two list sizes in §4 and the load calculation after reservations.
Lists are simple graphs on the host. A vertex's multiplicity is its degree. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles

universe u

variable {V : Type u} [Fintype V] {n d : ℕ} {θ : ℝ}
    {L T : Fin n → SimpleGraph V} {M D : SimpleGraph V}

noncomputable def load (L : Fin n → SimpleGraph V) (x : V) : ℝ :=
  ∑ j, ((L j).degree x : ℝ) / (L j).edgeFinset.card

/-- Only the single-edge paths of Theorem 4.1 are needed in §4. -/
structure Lists (M : SimpleGraph V) (L : Fin n → SimpleGraph V) (b : ℕ) (α : ℝ) : Prop where
  matching : ∀ x, M.degree x ≤ 1
  separate : Pairwise fun i j => Disjoint (L i).edgeSet (L j).edgeSet
  ends : ∀ j x y, (L j).Adj x y → x ∈ M.support ∧ y ∈ M.support ∧ ¬M.Adj x y
  lower : ∀ j, log b ^ 200 ≤ ((L j).edgeFinset.card : ℝ)
  upper : ∀ j, (L j).edgeFinset.card ≤ b ^ 2
  atMostTwo : ∀ j x, (L j).degree x ≤ 2
  total : ∀ x, ∑ j, (L j).degree x ≤ b ^ 2
  budget : ∀ x, load L x ≤ 1 - α

structure Pick (L : Fin n → SimpleGraph V) (D : SimpleGraph V) : Prop where
  listed : ∀ x y, D.Adj x y → ∃ j, (L j).Adj x y
  unique : ∀ j, ∃! e, e ∈ (L j).edgeSet ∧ e ∈ D.edgeSet

def ChooseLists (V : Type u) [Fintype V] (b : ℕ) (α : ℝ) : Prop :=
  ∀ (n : ℕ) (M : SimpleGraph V) (L : Fin n → SimpleGraph V), Lists M L b α →
    ∃ D, Pick L D ∧ IsLinearForest (M ⊔ D)

/-- The list data before reserving receiver edges. -/
structure Budget (L : Fin n → SimpleGraph V) (d : ℕ) (θ : ℝ) : Prop where
  separate : Pairwise fun i j => Disjoint (L i).edgeSet (L j).edgeSet
  lower : ∀ j, log d ^ 201 ≤ ((L j).edgeFinset.card : ℝ)
  upper : ∀ j, (L j).edgeFinset.card ≤ d ^ 2
  atMostTwo : ∀ j x, (L j).degree x ≤ 2
  budget : ∀ x, load L x ≤ 1 - θ / 3

structure Trimming (M : SimpleGraph V) (L T : Fin n → SimpleGraph V) (θ : ℝ) : Prop where
  matching : ∀ x, M.degree x ≤ 1
  subset : ∀ j, T j ≤ L j
  ends : ∀ j x y, (T j).Adj x y → x ∈ M.support ∧ y ∈ M.support ∧ ¬M.Adj x y
  retained : ∀ j, (1 - θ / 20) * (L j).edgeFinset.card ≤ ((T j).edgeFinset.card : ℝ)

theorem Budget.positive (h : Budget L d θ) (hd : 2 ≤ log d) (j : Fin n) :
    (0 : ℝ) < (L j).edgeFinset.card :=
  (pow_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hd) _).trans_le (h.lower j)

/-- Each incidence contributes at least 1/d² to the original load. -/
theorem Budget.total (h : Budget L d θ) (hd : 2 ≤ log d) (ht : 0 < θ) (x : V) :
    ∑ j, (L j).degree x ≤ d ^ 2 := by
  have hs : (∑ j, ((L j).degree x : ℝ)) ≤ load L x * (d : ℝ)^2 := by
    unfold load
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    have hl := h.positive hd j
    have hu : ((L j).edgeFinset.card : ℝ) ≤ (d : ℝ)^2 := by exact_mod_cast h.upper j
    exact le_trans (div_mul_cancel₀ _ hl.ne').symm.le
      (mul_le_mul_of_nonneg_left hu (div_nonneg (Nat.cast_nonneg _) hl.le))
  have hl : load L x ≤ 1 := (h.budget x).trans (sub_le_self _ (by positivity))
  have h' := hs.trans (mul_le_of_le_one_left (sq_nonneg _) hl)
  exact_mod_cast h'

theorem Budget.trim (h : Budget L d θ) (hd : 2 ≤ log d) (ht : 0 < θ)
    (ht' : θ < 1 / 10) (a : Trimming M L T θ) : Lists M T d (θ / 5) := by
  have hc : 1 / 2 ≤ 1 - θ / 20 := by linarith
  have hc' : 0 < 1 - θ / 20 := by linarith
  have hn (j) : (0 : ℝ) < (T j).edgeFinset.card :=
    lt_of_lt_of_le (mul_pos hc' (h.positive hd j)) (a.retained j)
  refine ⟨a.matching, fun i j hij =>
    (h.separate hij).mono (edgeSet_mono (a.subset i)) (edgeSet_mono (a.subset j)),
    a.ends, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hm : 1 ≤ (1 - θ / 20) * log d := by
      have hh := mul_le_mul hc hd (by norm_num) hc'.le
      linarith only [hh]
    have hl := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ log d ^ 200)
    rw [one_mul, mul_assoc, ← pow_succ'] at hl
    exact hl.trans ((mul_le_mul_of_nonneg_left (h.lower j) hc'.le).trans (a.retained j))
  · exact fun j => (card_le_card (edgeFinset_mono (a.subset j))).trans (h.upper j)
  · exact fun j x => (degree_le_of_le (a.subset j)).trans (h.atMostTwo j x)
  · exact fun x => (sum_le_sum fun i _ => degree_le_of_le (a.subset i)).trans (h.total hd ht x)
  · intro x
    have hb : (1 - θ / 20) * load T x ≤ load L x := by
      unfold load
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_div_assoc, div_le_div_iff₀ (hn i) (h.positive hd i)]
      have hm : ((T i).degree x : ℝ) ≤ (L i).degree x := by
        exact_mod_cast degree_le_of_le (v := x) (a.subset i)
      rw [mul_comm (1 - θ / 20), mul_assoc]
      exact mul_le_mul hm (a.retained i) (by positivity) (by positivity)
    apply le_of_mul_le_mul_left _ hc'
    linarith only [hb, h.budget x, sq_nonneg θ, ht]

end LinearArboricity.Cycles
