import LinearArboricity.HubWeight

/-! A free position on a real edge of a closed component is useful
unless it meets a blocked vertex. We count losses at both ends by
the bound on blocked neighbors. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Separation
open Body

universe u

variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {U X : Finset V}
    {A : Finset (SimpleGraph V)} {d k n : ℕ}

noncomputable def candidates (H : SimpleGraph V) (U X : Finset V) :=
  (Cycles.keep H (· ∈ U \ X)).edgeFinset

theorem clean_count (H : SimpleGraph V) (U X : Finset V) :
    ∑ x ∈ U, degIn H U x ≤ 2 * (candidates H U X).card + 2 * ∑ x ∈ U, degIn H X x := by
  let T := U \ X
  let Y := U ∩ X
  let D := Cycles.keep H (· ∈ T)
  have he : T ∪ Y = U := by
    ext x; simp [T,Y]; tauto
  have hd : Disjoint T Y := by
    exact disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hx).2 (mem_inter.mp hy).2
  have hh (f : V → ℕ) : ∑ x ∈ U, f x = ∑ x ∈ T, f x + ∑ x ∈ Y, f x :=
    he ▸ sum_union hd
  have ha : ∑ x ∈ T, degIn H T x ≤ 2 * (candidates H U X).card := by
    change ∑ x ∈ T, degIn H T x ≤ 2 * D.edgeFinset.card
    rw [← D.sum_degrees_eq_twice_card_edges]
    apply le_trans _ (sum_le_sum_of_subset (f := fun x => D.degree x) (subset_univ T))
    apply sum_le_sum
    intro x hx
    apply card_le_card
    intro y hy
    obtain ⟨hy,hy'⟩ := mem_inter.mp hy
    exact (mem_neighborFinset _ _ _).mpr ⟨(mem_neighborFinset _ _ _).mp hy,hx,hy'⟩
  have hb : ∑ x ∈ T, degIn H U x ≤
      ∑ x ∈ T, degIn H T x + ∑ x ∈ U, degIn H X x := by
    refine le_trans ?_ (Nat.add_le_add le_rfl (sum_le_sum_of_subset
      (f := degIn H X) (show T ⊆ U from sdiff_subset)))
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro y hy
    obtain ⟨hy,hy'⟩ := mem_inter.mp hy
    by_cases hn : y ∈ X
    · exact mem_union_right _ (mem_inter.mpr ⟨hy,hn⟩)
    · exact mem_union_left _ (mem_inter.mpr ⟨hy,mem_sdiff.mpr ⟨hy',hn⟩⟩)
  have hc : ∑ x ∈ Y, degIn H U x ≤ ∑ x ∈ U, degIn H X x := by
    rw [degIn_exchange]
    exact sum_le_sum fun x _ => degIn_mono H inter_subset_right x
  rw [hh]
  omega

/-! The empty family also covers the case without expanders. All
tags are counted before setting aside the surplus on one side. -/

variable {F D : SimpleGraph V} {T Z : Finset V} {a : ℝ} {r : V → ℕ} {g : ℕ}

open Potential

theorem component (hk : Kernel D univ T r a)
    (hi : ∀ x ∈ T, ∀ y ∈ T, H.Adj x y → F.Adj x y)
    (hc : ∀ v, (critical H F T Z r g v).card ≤ 2)
    (ha : Family G d A) (hd : 10 ≤ (d : ℝ))
    (hn : d ≤ n) (hg : n ≤ 2 ^ (g/2))
    (hl : 1000 ≤ (k : ℝ)) (hu : U.Nonempty)
    (hb : ∀ x ∈ U, degIn H X x ≤ 10)
    (p : V → ℝ)
    (hpos : 49/100 * k * U.card ≤ (∑ x ∈ U, degIn H U x : ℕ) +
      (201/100 : ℝ) * k * total d A)
    (ht : 19/20 * total d A ≤ ∑ v ∈ U, p v)
    (he : ∑ v, (p v - mass d A v)^2 ≤ total d A / 400) :
    n ≤ (candidates H U X).card ∨ (d : ℝ)/100 ≤ total d A := by
  by_cases hw : (d : ℝ)/100 ≤ total d A
  · exact Or.inr hw
  push Not at hw
  have hp : (0 : ℝ) < k := by linarith
  by_cases hx : U.card < n
  · have hs : ((∑ x ∈ U, degIn H U x : ℕ) : ℝ) ≤ 8 * U.card := by
      exact_mod_cast sparse_positions hk hi hc (Nat.mul_div_le g 2) (hx.trans_le hg)
    right
    apply hub_weight ha hd hu _ p ht he
    apply le_of_mul_le_mul_left _ hp
    linarith only [hpos,hs,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) U.card),
      Nat.cast_nonneg (α := ℝ) U.card]
  left
  have hh : ∑ x ∈ U, degIn H X x ≤ 10 * U.card :=
    (sum_le_sum hb).trans_eq (by rw [sum_const,smul_eq_mul,mul_comm])
  have hy : ((∑ x ∈ U, degIn H U x : ℕ) : ℝ) ≤
      2 * (candidates H U X).card + 20 * (U.card : ℝ) := by
    exact_mod_cast (show ∑ x ∈ U, degIn H U x ≤
      2 * (candidates H U X).card + 20 * U.card by have := clean_count H U X; omega)
  have hz : (n : ℝ) ≤ U.card := by exact_mod_cast le_of_not_gt hx
  have hw' : total d A ≤ (U.card : ℝ) / 100 := by
    have := (Nat.cast_le (α := ℝ)).mpr hn
    linarith
  apply Nat.cast_le (α := ℝ) |>.mp
  linarith only [hz,hpos,hy,Nat.cast_nonneg (α := ℝ) U.card,
    mul_le_mul_of_nonneg_left hw' hp.le,
    mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) U.card)]

end LinearArboricity.Separation
