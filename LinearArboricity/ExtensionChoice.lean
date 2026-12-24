import LinearArboricity.Extension
import LinearArboricity.Lower
import Mathlib.Tactic.Linarith

/-! Counting forbidden colors for the greedy insertions of v44 §2.4, Step 5. -/

open scoped Classical
open Finset

namespace LinearArboricity

universe u

variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {q d : ℕ} {t : ℝ}
  {F : Fin q → SimpleGraph V} {C : Finset (Finset V)} {U W : Finset V} {x y : V}

theorem cutSize_mono (h : H ≤ G) (U : Finset V) : cutSize H U ≤ cutSize G U := by
  refine sum_le_sum fun x _ => card_le_card ?_
  intro y hy
  obtain ⟨hy, hU⟩ := mem_sdiff.mp hy
  exact mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr (h ((H.mem_neighborFinset x y).mp hy)), hU⟩

theorem Partitions.cutSize_eq_sum (h : Partitions H F) (U : Finset V) :
    cutSize H U = ∑ i, cutSize (F i) U := by
  unfold cutSize
  symm
  rw [sum_comm]
  symm
  refine sum_congr rfl fun x _ => ?_
  have hcov : H.neighborFinset x \ U = univ.biUnion (fun i => (F i).neighborFinset x \ U) := by
    ext y
    simp only [mem_sdiff, SimpleGraph.mem_neighborFinset, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨hxy, hy⟩
      obtain ⟨i, hi⟩ := ((h.2.2 x y).mp hxy).exists
      exact ⟨i, hi, hy⟩
    · rintro ⟨i, hi, hy⟩
      exact ⟨h.2.1 i hi, hy⟩
  have hd : (univ : Finset (Fin q)).toSet.PairwiseDisjoint
      (fun i => (F i).neighborFinset x \ U) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro y hi hj
    simp only [mem_sdiff, SimpleGraph.mem_neighborFinset] at hi hj
    exact hij (((h.2.2 x y).mp (h.2.1 i hi.1)).unique hi.1 hj.1)
  exact (congrArg Finset.card hcov).trans (card_biUnion hd)

/-- With threshold t = γd, each end excludes fewer than half the palette.
The degree term counts all neighbors outside U. The last term bounds the
number of saturated colors after multiplication by t. -/
def CrossBudget (G : SimpleGraph V) (U : Finset V) (d q : ℕ) (t : ℝ) : Prop :=
  ∀ x ∈ U, 2 * ((((G.neighborFinset x \ U).card : ℝ) + ((d + 1 - U.card : ℕ) : ℝ)) * t +
    (cutSize G U : ℝ)) < q * t

def AllowedAt (F : Fin q → SimpleGraph V) (U : Finset V) (x : V)
    (d : ℕ) (t : ℝ) (i : Fin q) : Prop :=
  (F i).degree x = 0 ∧ (cutSize (F i) U : ℝ) < t ∧
  (oddCount F U ≤ d + 1 - U.card → ¬ Odd (cutSize (F i) U))

private noncomputable def blocked (F : Fin q → SimpleGraph V) (U : Finset V)
    (x : V) (d : ℕ) (t : ℝ) : Finset (Fin q) :=
  (univ.filter fun i => 0 < (F i).degree x) ∪
  (if oddCount F U ≤ d + 1 - U.card then
    univ.filter fun i => Odd (cutSize (F i) U) else ∅) ∪
  (univ.filter fun i => t ≤ (cutSize (F i) U : ℝ))

private theorem allowed_of_not_blocked {i : Fin q} (h : i ∉ blocked F U x d t) :
    AllowedAt F U x d t i := by
  simp only [blocked, mem_union, mem_filter, mem_univ, true_and, not_or] at h
  refine ⟨Nat.eq_zero_of_not_pos h.1.1, lt_of_not_ge h.2, fun hl ho => h.1.2 ?_⟩
  rw [if_pos hl]
  exact mem_filter.mpr ⟨mem_univ _, ho⟩

private theorem blocked_bound (hF : Partitions H F) (U : Finset V) (x : V) (d : ℕ)
    (ht : 0 < t) :
    ((blocked F U x d t).card : ℝ) * t ≤
      ((H.degree x : ℝ) + ((d + 1 - U.card : ℕ) : ℝ)) * t + (cutSize H U : ℝ) := by
  let A := univ.filter fun i => 0 < (F i).degree x
  let B := if oddCount F U ≤ d + 1 - U.card then
    univ.filter fun i => Odd (cutSize (F i) U) else ∅
  let D := univ.filter fun i => t ≤ (cutSize (F i) U : ℝ)
  have ha : A.card ≤ H.degree x := by
    calc
      _ = ∑ _ ∈ A, 1 := by simp
      _ ≤ ∑ i ∈ A, (F i).degree x := sum_le_sum fun _ hi => (mem_filter.mp hi).2
      _ ≤ ∑ i, (F i).degree x := sum_le_sum_of_subset (subset_univ A)
      _ = _ := (hF.degree_eq_sum x).symm
  have hb : B.card ≤ d + 1 - U.card := by
    unfold B
    split
    · exact ‹oddCount F U ≤ _›
    · simp
  have hd : (D.card : ℝ) * t ≤ cutSize H U := by
    calc
      _ = ∑ _ ∈ D, t := by simp
      _ ≤ ∑ i ∈ D, (cutSize (F i) U : ℝ) := sum_le_sum fun _ hi => (mem_filter.mp hi).2
      _ ≤ ∑ i, (cutSize (F i) U : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ D) fun _ _ _ => Nat.cast_nonneg _
      _ = _ := by rw [hF.cutSize_eq_sum]; simp
  have hn : (blocked F U x d t).card ≤ H.degree x + (d + 1 - U.card) + D.card :=
    (card_union_le (A ∪ B) D).trans
      (Nat.add_le_add_right ((card_union_le A B).trans (Nat.add_le_add ha hb)) _)
  have hn' : ((blocked F U x d t).card : ℝ) ≤
      (H.degree x : ℝ) + ((d + 1 - U.card : ℕ) : ℝ) + D.card := by exact_mod_cast hn
  refine (mul_le_mul_of_nonneg_right hn' ht.le).trans ?_
  rw [add_mul]
  exact add_le_add le_rfl hd

private theorem blocked_lt_half (hF : Partitions H F) (hH : H ≤ outsideClusters G C)
    (hU : U ∈ C) (hx : x ∈ U) (ht : 0 < t) (hb : CrossBudget G U d q t) :
    2 * (((blocked F U x d t).card : ℝ) * t) < q * t := by
  have hdeg : H.degree x ≤ (G.neighborFinset x \ U).card := by
    apply card_le_card
    intro y hy
    have hxy := hH ((H.mem_neighborFinset x y).mp hy)
    exact mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr hxy.1, hxy.2 U hU hx⟩
  have hcut := cutSize_mono (G := G) (H := H) (fun _ _ h => (hH h).1) U
  have hd' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hdeg) ht.le
  have hc' := Nat.cast_le (α := ℝ) |>.mpr hcut
  linarith [blocked_bound hF U x d ht, hb x hx]

theorem choose_cross_color (hF : Partitions H F) (hH : H ≤ outsideClusters G C)
    (hU : U ∈ C) (hx : x ∈ U) (hW : W ∈ C) (hy : y ∈ W) (ht : 0 < t)
    (hb : ∀ A ∈ C, CrossBudget G A d q t) :
    ∃ i, AllowedAt F U x d t i ∧ AllowedAt F W y d t i := by
  by_contra h
  have hall : univ ⊆ blocked F U x d t ∪ blocked F W y d t := by
    intro i _
    by_contra hi
    have hn := not_or.mp (mt mem_union.mpr hi)
    exact h ⟨i, allowed_of_not_blocked hn.1, allowed_of_not_blocked hn.2⟩
  have hle : q ≤ (blocked F U x d t).card + (blocked F W y d t).card := by
    simpa using (card_le_card hall).trans (card_union_le _ _)
  have hc : (q : ℝ) ≤ ((blocked F U x d t).card : ℝ) + (blocked F W y d t).card := by
    exact_mod_cast hle
  linarith [mul_le_mul_of_nonneg_right hc ht.le,
    blocked_lt_half hF hH hU hx ht (hb U hU), blocked_lt_half hF hH hW hy ht (hb W hW)]

end LinearArboricity
