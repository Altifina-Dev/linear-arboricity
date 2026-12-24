import LinearArboricity.CutTransferZoneReturn

/-! Adjusting the number of unreserved vertices with connections of two lengths. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U I : Type*} [Fintype U] [Fintype I] [Nonempty U] {E : U → U → Prop}
    {ζ t : ℝ} {w : I → ℕ} {S : I → Finset U}

variable {x y : I → U} {L : I → List (Finset U)} {P : I → List U}

noncomputable def occupied (x y : I → U) (P : I → List U) : Finset U :=
  univ.biUnion fun i ↦ (x i :: (P i ++ [y i])).toFinset

omit [Fintype U] [Nonempty U] in
theorem Complete.count (h : Complete E x y L P) :
    (occupied x y P).card = ∑ i, ((L i).length + 2) := by
  unfold occupied
  rw [card_biUnion (fun i _ j _ hij ↦ h.2 i j hij)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [List.toFinset_card_of_nodup (h.1 i).2.1, List.length_cons, List.length_append,
    route_length (h.1 i).1]
  rfl

omit [Fintype U] [Nonempty U] in
theorem occupied_ends (x y : I → U) (P : I → List U) (i : I) :
    x i ∈ occupied x y P ∧ y i ∈ occupied x y P := by
  constructor <;> exact mem_biUnion.mpr ⟨i, mem_univ _, by simp⟩

omit [Fintype U] [Nonempty U] in
theorem lengths_mod {m n : ℕ} (hm : 0 < m) (hi : m ≤ Fintype.card I)
    (A : List (Finset U)) (ha : 0 < A.length)
    (hn : Fintype.card I * (A.length+2) ≤ n) :
    ∃ B : I → List (Finset U), (∀ i, B i = A ∨ B i = A.dropLast) ∧
      m ∣ n - ∑ i, ((B i).length+2) := by
  let d := Fintype.card I * (A.length+2)
  let r := n-d
  let s := m - (r % m)
  have he : s ≤ (univ : Finset I).card := by
    rw [card_univ]
    exact (Nat.sub_le _ _).trans hi
  obtain ⟨J, _, hJ⟩ := exists_subset_card_eq he
  let B (i : I) := if i ∈ J then A.dropLast else A
  refine ⟨B, fun i ↦ by unfold B; split <;> simp, ?_⟩
  have hh : (∑ i, ((B i).length+2)) + s = d := by
    have hc : s = ∑ i, if i ∈ J then 1 else 0 := by
      rw [← sum_filter]
      simp [hJ]
    rw [hc, ← sum_add_distrib]
    refine Eq.trans (sum_congr rfl (g := fun _ ↦ A.length+2) (fun i _ ↦ ?_)) ?_
    · unfold B
      split <;> simp
      omega
    · simp [d]
  have hr : r + s = m * (r/m + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    dsimp only [s]
    have := Nat.mod_add_div r m
    have := Nat.mod_lt r hm
    omega
  have hd : d ≤ n := hn
  have he' : n - ∑ i, ((B i).length+2) = r + s := by unfold r; omega
  exact ⟨_, he'.trans hr⟩

end LinearArboricity.Cut
