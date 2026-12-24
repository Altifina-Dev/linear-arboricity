import LinearArboricity.DenseThreshold
import LinearArboricity.Recolor

/-! The degree identity and size estimates in v44 §5.1. A graph restricted
to U is represented on V with every vertex outside U isolated. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense

universe u

variable {V : Type u} [Fintype V] {H : SimpleGraph V} {q : ℕ} {U : Finset V}
  {T I : Fin q → Finset V} {p : Fin q → V → V} {γ : ℝ}

structure Valid (H : SimpleGraph V) (U : Finset V) (T I : Fin q → Finset V)
    (p : Fin q → V → V) : Prop where
  confined : ∀ ⦃x y⦄, H.Adj x y → x ∈ U
  terms : ∀ i, T i ⊆ U
  isolates : ∀ i, I i ⊆ U
  disjoint : ∀ i, Disjoint (T i) (I i)
  nonempty : ∀ i, (T i).Nonempty
  pairs : ∀ i, PairsOn (T i) (p i)
  wheel : ∀ x ∈ U, H.degree x + ∑ i, weight (T i) (I i) x = 2 * q

def Solved (H : SimpleGraph V) (T I : Fin q → Finset V) (U : Finset V)
    (p : Fin q → V → V) : Prop :=
  ∃ K : Fin q → SimpleGraph V, Partitions H K ∧
    ∀ i, (∀ x ∈ U, (K i).degree x + weight (T i) (I i) x = 2) ∧
      ∀ x ∈ T i, (K i).Reachable x (p i x)

noncomputable def load (T I : Fin q → Finset V) (x : V) : ℕ :=
  ∑ i, if x ∈ T i ∪ I i then 1 else 0

/-- The factor 2 on terminal vertices in the size condition pays for
the future middle vertex of each short path. -/
structure SparseSupports (U : Finset V) (T I : Fin q → Finset V) (γ : ℝ) : Prop where
  small : ∀ i, 2 * ((T i).card : ℝ) + (I i).card ≤ 2 * γ ^ 2 * U.card
  light : ∀ x ∈ U, (load T I x : ℝ) ≤ 5 * γ * U.card

structure Scale (U : Finset V) (q : ℕ) (γ : ℝ) : Prop where
  positive : 0 < γ
  small : γ ≤ 1 / 100
  large : 1 ≤ γ * U.card
  q_upper : q ≤ U.card
  q_lower : (1 - γ ^ 2) * U.card ≤ 2 * (q : ℝ)

omit [Fintype V] in
lemma weight_bounds (hdisj : ∀ i, Disjoint (T i) (I i)) (x : V) :
    load T I x ≤ ∑ i, weight (T i) (I i) x ∧
    ∑ i, weight (T i) (I i) x ≤ 2 * load T I x := by
  unfold load
  rw [mul_sum]
  constructor <;> refine sum_le_sum fun i _ => ?_ <;> by_cases ht : x ∈ T i
  · simp [ht, weight]
  · by_cases hi : x ∈ I i <;> simp [ht, hi, weight]
  · have hi := Finset.disjoint_left.mp (hdisj i) ht
    simp [ht, hi, weight]
  · by_cases hi : x ∈ I i <;> simp [ht, hi, weight]

lemma Valid.load_sum (hv : Valid H U T I p) :
    ∑ x ∈ U, load T I x = ∑ i, (T i ∪ I i).card := by
  unfold load
  rw [sum_comm]
  exact sum_congr rfl fun i _ => indicator_sum (union_subset (hv.terms i) (hv.isolates i))

lemma Valid.degree_le (hv : Valid H U T I p) (x : V) : H.degree x ≤ U.card := by
  refine card_le_card fun y hy => ?_
  exact hv.confined ((H.mem_neighborFinset x y).mp hy).symm

lemma Valid.palette (hv : Valid H U T I p) (hn : 0 < U.card)
    (hg : 0 < γ) (hg' : γ ≤ 1 / 100)
    (hs : ∀ i, ((T i ∪ I i).card : ℝ) ≤ γ ^ 2 * U.card) :
    q ≤ U.card ∧ 2 * (q : ℝ) ≤ (1 + 2 * γ ^ 2) * U.card := by
  have he : U.card * (2 * q) ≤ U.card * U.card + 2 * ∑ i, (T i ∪ I i).card := by
    calc
      _ = ∑ _ ∈ U, 2 * q := by simp
      _ ≤ ∑ x ∈ U, (U.card + 2 * load T I x) := by
        refine sum_le_sum fun x hx => ?_
        rw [← hv.wheel x hx]
        exact Nat.add_le_add (hv.degree_le x) (weight_bounds hv.disjoint x).2
      _ = _ := by rw [sum_add_distrib, ← mul_sum, hv.load_sum]; simp
  have he' : (U.card : ℝ) * (2 * q) ≤ U.card * (U.card : ℝ) +
      2 * ∑ i, ((T i ∪ I i).card : ℝ) := by exact_mod_cast he
  have ha : ∑ i, ((T i ∪ I i).card : ℝ) ≤ (q : ℝ) * (γ ^ 2 * U.card) := by
    simpa using sum_le_sum (s := univ) (fun i _ => hs i)
  have hc : 2 * (q : ℝ) ≤ (U.card : ℝ) + 2 * γ ^ 2 * q := by
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < U.card by exact_mod_cast hn)
    linarith only [he', ha]
  have hs' : 2 * γ ^ 2 ≤ 1 := by nlinarith
  have hq : (q : ℝ) ≤ U.card := by
    linarith only [hc, mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg q)]
  refine ⟨by exact_mod_cast hq, ?_⟩
  linarith only [hc, mul_le_mul_of_nonneg_left hq (sq_nonneg γ)]

lemma Valid.initialize (hv : Valid H U T I p) (hn : 0 < U.card)
    (hg : 0 < γ) (hg' : γ ≤ 1 / 100) (hl : 1 ≤ γ * U.card)
    (hs : ∀ i, ((T i ∪ I i).card : ℝ) ≤ γ ^ 2 * U.card)
    (hd : ∀ x ∈ U, (1 - γ ^ 2) * U.card ≤ (H.degree x : ℝ)) :
    Scale U q γ ∧ SparseSupports U T I γ := by
  obtain ⟨hu, hq⟩ := hv.palette hn hg hg' hs
  have hd' (x) (hx : x ∈ U) : (H.degree x : ℝ) + load T I x ≤ 2 * (q : ℝ) := by
    exact_mod_cast (Nat.add_le_add_left (weight_bounds hv.disjoint x).1
      (H.degree x)).trans_eq (hv.wheel x hx)
  refine ⟨⟨hg, hg', hl, hu, ?_⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx⟩ := card_pos.mp hn
    linarith only [hd x hx, hd' x hx, Nat.cast_nonneg (α := ℝ) (load T I x)]
  · intro i
    have := hs i
    rw [card_union_of_disjoint (hv.disjoint i), Nat.cast_add] at this
    linarith only [this, Nat.cast_nonneg (α := ℝ) (I i).card]
  · intro x hx
    have hsq : 3 * γ ^ 2 ≤ 5 * γ := by nlinarith
    linarith only [hd x hx, hd' x hx, hq,
      mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg U.card)]

lemma Valid.minimum (hv : Valid H U T I p) (hc : Scale U q γ)
    (hs : SparseSupports U T I γ) {x : V} (hx : x ∈ U) :
    (1 - 11 * γ) * U.card ≤ (H.degree x : ℝ) := by
  have he : 2 * (q : ℝ) ≤ H.degree x + 2 * (load T I x : ℝ) := by
    exact_mod_cast (hv.wheel x hx).symm.trans_le
      (Nat.add_le_add_left (weight_bounds hv.disjoint x).2 (H.degree x))
  have hg : γ ^ 2 ≤ γ := by nlinarith only [hc.positive, hc.small]
  linarith only [hc.q_lower, hs.light x hx, he,
    mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg U.card)]

end LinearArboricity.Dense
