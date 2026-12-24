import LinearArboricity.ExtensionChoice
import LinearArboricity.Local

/-! Cut counts and parity under the insertions of v44 §2.4, Step 5. -/

open scoped Classical
open Finset

namespace LinearArboricity

universe u

variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {q d : ℕ} {t : ℝ}
  {F F' : Fin q → SimpleGraph V} {U : Finset V} {x y : V} {i : Fin q}

theorem cutSize_addEdge (hx : x ∈ U) (hy : y ∉ U) (hn : ¬ H.Adj x y) :
    cutSize (addEdge H x y) U = cutSize H U + 1 := by
  have hne : x ≠ y := fun he => hy (he ▸ hx)
  have heq : (addEdge H x y).neighborFinset x \ U = insert y (H.neighborFinset x \ U) := by
    ext z
    by_cases hz : z = y
    · simp [hz, addEdge_adj, hne, hy]
    · simp [hz, addEdge_adj, hne]
  have hrest : ∑ z ∈ U.erase x, ((addEdge H x y).neighborFinset z \ U).card =
      ∑ z ∈ U.erase x, (H.neighborFinset z \ U).card := by
    refine sum_congr rfl fun z hz => congrArg Finset.card ?_
    obtain ⟨hzx, hz⟩ := mem_erase.mp hz
    have hzy : z ≠ y := fun he => hy (he ▸ hz)
    ext w
    simp [addEdge_adj, hzx, hzy]
  have hnot : y ∉ H.neighborFinset x \ U := by simp [hn]
  unfold cutSize
  rw [← add_sum_erase U _ hx, ← add_sum_erase U _ hx, heq, card_insert_of_notMem hnot, hrest]
  omega

theorem cutSize_addEdge_outside (H : SimpleGraph V) (hx : x ∉ U) (hy : y ∉ U) :
    cutSize (addEdge H x y) U = cutSize H U := by
  refine cutSize_congr fun z hz w _ => ?_
  have hzx : z ≠ x := fun he => hx (he ▸ hz)
  have hzy : z ≠ y := fun he => hy (he ▸ hz)
  simp [addEdge_adj, hzx, hzy]

/-- Changing only one color count can cost at most one odd color. -/
theorem oddCount_loss (i : Fin q)
    (he : ∀ j, j ≠ i → cutSize (F' j) U = cutSize (F j) U) :
    oddCount F U ≤ oddCount F' U + 1 := by
  let A := univ.filter fun j => Odd (cutSize (F j) U)
  let B := univ.filter fun j => Odd (cutSize (F' j) U)
  have hs : A ⊆ insert i B := by
    intro j hj
    by_cases hji : j = i
    · exact mem_insert.mpr (.inl hji)
    · apply mem_insert_of_mem
      apply mem_filter.mpr
      exact ⟨mem_univ _, (he j hji).symm ▸ (mem_filter.mp hj).2⟩
  exact (card_le_card hs).trans (card_insert_le _ _)

/-- If the chosen count was even, increasing it by one gains an odd color. -/
theorem oddCount_gain (he : ∀ j, j ≠ i → cutSize (F' j) U = cutSize (F j) U)
    (hi : cutSize (F' i) U = cutSize (F i) U + 1) (ho : ¬ Odd (cutSize (F i) U)) :
    oddCount F U + 1 ≤ oddCount F' U := by
  let A := univ.filter fun j => Odd (cutSize (F j) U)
  let B := univ.filter fun j => Odd (cutSize (F' j) U)
  have hnot : i ∉ A := fun h => ho (mem_filter.mp h).2
  have hs : insert i A ⊆ B := by
    intro j hj
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · rw [hi, Nat.odd_add_one]
      exact ho
    · rw [he j (fun e => hnot (e ▸ hj))]
      exact (mem_filter.mp hj).2
  change A.card + 1 ≤ B.card
  rw [← card_insert_of_notMem hnot]
  exact card_le_card hs

/-- The remaining uncolored edges of the cut can supply at most one odd color
apiece. This lower bound starts at g_U and ends at h_U. -/
def CrossProgress (G H : SimpleGraph V) (F : Fin q → SimpleGraph V) (U : Finset V)
    (d : ℕ) (t : ℝ) : Prop :=
  (∀ j, (cutSize (F j) U : ℝ) ≤ t + 1) ∧
  d + 1 - U.card - (cutSize G U - cutSize H U) ≤ oddCount F U

theorem CrossProgress.insert (hp : CrossProgress G H F U d t)
    (hF : Partitions H F) (hn : ¬ H.Adj x y) (hx : x ∈ U) (hy : y ∉ U)
    (hi : AllowedAt F U x d t i) :
    CrossProgress G (addEdge H x y) (insertColor F i x y) U d t := by
  have he : ∀ j, j ≠ i → cutSize (insertColor F i x y j) U = cutSize (F j) U := by
    intro j hj
    simp [insertColor, hj]
  have hc : cutSize (insertColor F i x y i) U = cutSize (F i) U + 1 := by
    simp only [insertColor, if_true]
    exact cutSize_addEdge hx hy (fun h => hn (hF.2.1 i h))
  refine ⟨fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · rw [hj, hc, Nat.cast_add, Nat.cast_one]
      exact add_le_add hi.2.1.le le_rfl
    · rw [he j hj]
      exact hp.1 j
  · rw [cutSize_addEdge hx hy hn]
    by_cases hneed : oddCount F U ≤ d + 1 - U.card
    · have hgain := oddCount_gain he hc (hi.2.2 hneed)
      have := hp.2
      omega
    · have hloss := oddCount_loss i he
      omega

theorem CrossProgress.outside (hp : CrossProgress G H F U d t)
    (hx : x ∉ U) (hy : y ∉ U) (i : Fin q) :
    CrossProgress G (addEdge H x y) (insertColor F i x y) U d t := by
  have he : ∀ j, cutSize (insertColor F i x y j) U = cutSize (F j) U := by
    intro j
    by_cases hj : j = i
    · simp [insertColor, hj, cutSize_addEdge_outside _ hx hy]
    · simp [insertColor, hj]
  simpa only [CrossProgress, oddCount, he, cutSize_addEdge_outside _ hx hy] using hp

end LinearArboricity
