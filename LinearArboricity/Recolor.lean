import LinearArboricity.ExtensionParity

/-! A single edge changes color in §2.4, Steps 3 and 4. Delete the edge
before adding it to the new color. This also records the exact parity change. -/

open scoped Classical
open Finset SimpleGraph

namespace LinearArboricity

universe u

variable {V : Type u} {G H : SimpleGraph V} {q : ℕ} {x w : V} {i j : Fin q}
    {U D : Finset V} {F F' : Fin q → SimpleGraph V}

def eraseEdge (G : SimpleGraph V) (x w : V) : SimpleGraph V :=
  G \ fromEdgeSet {s(x, w)}

theorem eraseEdge_adj (G : SimpleGraph V) (x w a b : V) :
    (eraseEdge G x w).Adj a b ↔ G.Adj a b ∧ s(a, b) ≠ s(x, w) := by
  simp only [eraseEdge, sdiff_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
  exact and_congr_right fun h ↦ by simp [h.ne]

theorem eraseEdge_le (G : SimpleGraph V) (x w : V) : eraseEdge G x w ≤ G :=
  fun _ _ h ↦ h.1

theorem eraseEdge_missing (G : SimpleGraph V) (x w : V) :
    ¬ (eraseEdge G x w).Adj x w := by simp [eraseEdge_adj]

theorem eraseEdge_of_not_adj (h : ¬ G.Adj x w) : eraseEdge G x w = G := by
  refine le_antisymm (eraseEdge_le _ _ _) fun a b hab ↦ ?_
  exact (eraseEdge_adj _ _ _ _ _).mpr ⟨hab, fun he ↦ h ((G.adj_congr_of_sym2 he).mp hab)⟩

theorem add_eraseEdge (h : G.Adj x w) : addEdge (eraseEdge G x w) x w = G := by
  ext a b
  rw [addEdge_adj, eraseEdge_adj, ← Sym2.eq_iff]
  constructor
  · rintro (ha | ha)
    · exact ha.1
    · exact (G.adj_congr_of_sym2 ha.1).mpr h
  · intro hab
    by_cases he : s(a, b) = s(x, w)
    · exact .inr ⟨he, h.ne⟩
    · exact .inl ⟨hab, he⟩

def recolor (F : Fin q → SimpleGraph V) (i : Fin q) (x w : V) :=
  insertColor (fun k ↦ eraseEdge (F k) x w) i x w

variable [Fintype V]

theorem Partitions.delete (hp : Partitions G F) (x w : V) :
    Partitions (eraseEdge G x w) (fun k ↦ eraseEdge (F k) x w) := by
  refine ⟨fun k ↦ ⟨(hp.1 k).1.anti (eraseEdge_le _ _ _),
    fun y ↦ (degree_le_of_le (eraseEdge_le _ _ _)).trans ((hp.1 k).2 y)⟩, ?_, ?_⟩
  · intro k a b h
    exact ⟨hp.2.1 k h.1, h.2⟩
  · intro a b
    constructor
    · intro hab
      obtain ⟨k, hk, hu⟩ := (hp.2.2 a b).mp hab.1
      exact ⟨k, ⟨hk, hab.2⟩, fun l hl ↦ hu l hl.1⟩
    · rintro ⟨k, hk, _⟩
      exact ⟨hp.2.1 k hk.1, hk.2⟩

theorem Partitions.recolor (hp : Partitions G F) (h : G.Adj x w)
    (hx : (F i).degree x = 0) (hw : (F i).degree w ≤ 1) :
    Partitions G (recolor F i x w) := by
  have hn : ¬ (F i).Adj x w := fun ha ↦
    (Nat.ne_of_gt (((F i).degree_pos_iff_exists_adj x).mpr ⟨w, ha⟩)) hx
  have he := eraseEdge_of_not_adj hn
  have hnew := (hp.delete x w).insertColor i h.ne (eraseEdge_missing _ _ _)
    (by rwa [he]) (by rwa [he])
  rw [add_eraseEdge h] at hnew
  exact hnew

omit [Fintype V] in
theorem recolor_new (hn : ¬ (F i).Adj x w) :
    recolor F i x w i = addEdge (F i) x w := by
  simp [recolor, insertColor, eraseEdge_of_not_adj hn]

omit [Fintype V] in
theorem recolor_old (hne : j ≠ i) : recolor F i x w j = eraseEdge (F j) x w := by
  simp [recolor, insertColor, hne]

theorem Partitions.recolor_other (hp : Partitions G F) (hj : (F j).Adj x w)
    {k : Fin q} (hki : k ≠ i) (hkj : k ≠ j) : LinearArboricity.recolor F i x w k = F k := by
  rw [recolor_old hki]
  exact eraseEdge_of_not_adj fun hk ↦ hkj (((hp.2.2 x w).mp (hp.2.1 j hj)).unique hk hj)

omit [Fintype V] in
theorem recolor_off {z : V} (hx : z ≠ x) (hw : z ≠ w) (k : Fin q) (y : V) :
    (recolor F i x w k).Adj z y ↔ (F k).Adj z y := by
  simp [recolor, insertColor_adj, eraseEdge_adj, hx, hw]

theorem degree_recolor_off {z : V} (hx : z ≠ x) (hw : z ≠ w) (k : Fin q) :
    (recolor F i x w k).degree z = (F k).degree z := by
  apply congrArg Finset.card
  ext y
  simp [recolor_off hx hw]

theorem cutSize_eraseEdge (hx : x ∈ U) (hw : w ∉ U) (h : H.Adj x w) :
    cutSize H U = cutSize (eraseEdge H x w) U + 1 := by
  have he := cutSize_addEdge hx hw (eraseEdge_missing H x w)
  rwa [add_eraseEdge h] at he

theorem cutSize_recolor_le (hx : x ∈ U) (hw : w ∉ U) (k : Fin q) :
    cutSize (recolor F i x w k) U ≤ cutSize (F k) U + 1 := by
  have h := cutSize_mono (eraseEdge_le (F k) x w) U
  by_cases hk : k = i
  · simp only [recolor, insertColor, if_pos hk, cutSize_addEdge hx hw (eraseEdge_missing _ _ _)]
    omega
  · rw [recolor_old hk]
    omega

theorem incidence_recolor_le (hx : x ∈ D) (hw : w ∉ D) (k : Fin q) :
    (∑ z ∈ D, (recolor F i x w k).degree z) ≤ (∑ z ∈ D, (F k).degree z) + 1 := by
  have hne : x ≠ w := fun e ↦ hw (e ▸ hx)
  have heq : ∑ z ∈ D.erase x, (recolor F i x w k).degree z =
      ∑ z ∈ D.erase x, (F k).degree z := by
    refine sum_congr rfl fun z hz ↦ degree_recolor_off (mem_erase.mp hz).1 ?_ k
    exact fun e ↦ hw (e ▸ (mem_erase.mp hz).2)
  have h : (eraseEdge (F k) x w).degree x ≤ (F k).degree x :=
    degree_le_of_le (eraseEdge_le _ _ _)
  rw [← add_sum_erase _ _ hx, ← add_sum_erase D (fun z ↦ (F k).degree z) hx, heq]
  by_cases hk : k = i
  · have hk' : recolor F i x w k = addEdge (eraseEdge (F k) x w) x w := by
      simp [recolor, insertColor, hk]
    rw [hk', degree_addEdge_left hne (eraseEdge_missing _ _ _)]
    omega
  · rw [recolor_old hk]
    omega

noncomputable def oddColors (F : Fin q → SimpleGraph V) (U : Finset V) : Finset (Fin q) :=
  univ.filter fun i ↦ Odd (cutSize (F i) U)

@[simp] theorem mem_oddColors : i ∈ oddColors F U ↔ Odd (cutSize (F i) U) := by
  simp [oddColors]

theorem card_oddColors (F : Fin q → SimpleGraph V) (U : Finset V) :
    (oddColors F U).card = oddCount F U := rfl

/-- On recoloring an edge of even color j to a different color i, the parity
at j becomes odd, and the parity at i toggles. -/
theorem oddColors_recolor (hp : Partitions G F) (hx : x ∈ U) (hw : w ∉ U)
    (hj : (F j).Adj x w) (hne : j ≠ i) (he : j ∉ oddColors F U) :
    oddColors (recolor F i x w) U =
      insert j (if i ∈ oddColors F U then (oddColors F U).erase i else insert i (oddColors F U)) := by
  have hn : ¬ (F i).Adj x w := fun hi ↦
    hne (((hp.2.2 x w).mp (hp.2.1 j hj)).unique hj hi)
  ext k
  by_cases hk : k = j
  · subst k
    rw [mem_oddColors, recolor_old hne, mem_insert, or_iff_left_of_imp (fun _ ↦ rfl)]
    rw [mem_oddColors, cutSize_eraseEdge hx hw hj, Nat.odd_add_one, not_not] at he
    exact iff_of_true he rfl
  rw [mem_insert, or_iff_right hk]
  by_cases hki : k = i
  · subst k
    rw [mem_oddColors, recolor_new hn, cutSize_addEdge hx hw hn, Nat.odd_add_one,
      ← mem_oddColors]
    split <;> simp_all only [mem_erase, mem_insert, ne_eq, not_true_eq_false, false_and,
      true_or, not_false_eq_true]
  · rw [mem_oddColors, hp.recolor_other hj hki hk, ← mem_oddColors]
    split <;> simp [hki]

theorem oddCount_recolor (hp : Partitions G F) (hx : x ∈ U) (hw : w ∉ U)
    (hj : (F j).Adj x w) (hne : j ≠ i) (he : j ∉ oddColors F U) :
    oddCount (recolor F i x w) U =
      oddCount F U + if i ∈ oddColors F U then 0 else 2 := by
  rw [← card_oddColors, ← card_oddColors, oddColors_recolor hp hx hw hj hne he]
  split
  · rename_i hi
    rw [card_insert_of_notMem (fun hj' ↦ he (mem_of_mem_erase hj')), card_erase_add_one hi,
      add_zero]
  · rename_i hi
    have hnot : j ∉ insert i (oddColors F U) := by simp [hne, he]
    rw [card_insert_of_notMem hnot, card_insert_of_notMem hi]

end LinearArboricity
