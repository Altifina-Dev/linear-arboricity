import LinearArboricity.Recolor

/-!
# Recoloring one or two stars, §2.4 Step 4

If the available color at a center is even, a single recoloring suffices.
If two centers share an available odd color, first use one center. At the
second center that color is still available and now even. The first edge's
old color is odd and its end meets the new color, so the second choice
automatically avoids both.
-/

open scoped Classical
open Finset

namespace LinearArboricity

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {q g k l : ℕ} {i j : Fin q}
    {U D W : Finset V} {w x : V} {F F' F'' : Fin q → SimpleGraph V}

/-- The incidence count bounds the number of vertices already meeting i.
Each forbidden color excludes at most two edges at the center. -/
theorem choose_star_edge (hp : Partitions G F) (i : Fin q)
    (hbig : (∑ z ∈ D, (F i).degree z) + 2 * (oddCount F U + 1) < degIn G D w) :
    ∃ x ∈ D, (F i).degree x = 0 ∧ ∃ j, (F j).Adj x w ∧ j ≠ i ∧ j ∉ oddColors F U := by
  let S := insert i (oddColors F U)
  let A := S.biUnion fun j ↦ (F j).neighborFinset w
  let B := D.filter fun x ↦ 0 < (F i).degree x
  have ha : A.card ≤ 2 * (oddCount F U + 1) := by
    calc
      _ ≤ ∑ j ∈ S, ((F j).neighborFinset w).card := card_biUnion_le
      _ ≤ ∑ _j ∈ S, 2 := sum_le_sum fun j _ ↦ (hp.1 j).2 w
      _ = 2 * S.card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (card_insert_le _ _)
  have hb : B.card ≤ ∑ x ∈ D, (F i).degree x := by
    calc
      _ = ∑ _x ∈ B, 1 := by simp
      _ ≤ ∑ x ∈ B, (F i).degree x := sum_le_sum fun _ hx ↦ (mem_filter.mp hx).2
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have hlt : (B ∪ A).card < (G.neighborFinset w ∩ D).card :=
    lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add hb ha)) hbig
  obtain ⟨x, hx, hn⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hw, hD⟩ := mem_inter.mp hx
  obtain ⟨hB, hA⟩ := not_or.mp (mt mem_union.mpr hn)
  have hzero : (F i).degree x = 0 :=
    Nat.eq_zero_of_not_pos fun h ↦ hB (mem_filter.mpr ⟨hD, h⟩)
  obtain ⟨j, hj⟩ := ((hp.2.2 x w).mp ((G.mem_neighborFinset w x).mp hw).symm).exists
  have hns : j ∉ S := fun hs ↦ hA
    (mem_biUnion.mpr ⟨j, hs, ((F j).mem_neighborFinset w x).mpr hj.symm⟩)
  exact ⟨x, hD, hzero, j, hj, fun he ↦ hns (mem_insert.mpr (.inl he)),
    fun h ↦ hns (mem_insert_of_mem h)⟩

/-- Bookkeeping for at most k recolorings at U. Edges not touching U or W
at a specified endpoint retain their original colors there. -/
structure StarChanges (U D W : Finset V) (F F' : Fin q → SimpleGraph V) (k : ℕ) : Prop where
  cuts : ∀ i, cutSize (F' i) U ≤ cutSize (F i) U + k
  counts : ∀ i, (∑ z ∈ D, (F' i).degree z) ≤ (∑ z ∈ D, (F i).degree z) + k
  fixed : ∀ z ∉ U, z ∉ W → ∀ i y, (F' i).Adj z y ↔ (F i).Adj z y

theorem StarChanges.refl (U D W : Finset V) (F : Fin q → SimpleGraph V) (k : ℕ) :
    StarChanges U D W F F k :=
  ⟨fun _ ↦ Nat.le_add_right _ _, fun _ ↦ Nat.le_add_right _ _, fun _ _ _ _ _ ↦ Iff.rfl⟩

theorem StarChanges.trans (h : StarChanges U D W F F' k)
    (h' : StarChanges U D W F' F'' l) : StarChanges U D W F F'' (k + l) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun z hz hw i y ↦
    (h'.fixed z hz hw i y).trans (h.fixed z hz hw i y)⟩
  · have := h.cuts i
    have := h'.cuts i
    omega
  · have := h.counts i
    have := h'.counts i
    omega

theorem StarChanges.mono (h : StarChanges U D W F F' k) (hle : k ≤ l) :
    StarChanges U D W F F' l :=
  ⟨fun i ↦ (h.cuts i).trans (Nat.add_le_add_left hle _),
    fun i ↦ (h.counts i).trans (Nat.add_le_add_left hle _), h.fixed⟩

theorem star_change (hD : D ⊆ U) (hx : x ∈ D) (hw : w ∈ W) (hw' : w ∉ U) :
    StarChanges U D W F (recolor F i x w) 1 :=
  ⟨cutSize_recolor_le (hD hx) hw', incidence_recolor_le hx (fun h ↦ hw' (hD h)),
    fun _ hz hz' ↦ recolor_off (fun he ↦ hz (he.symm ▸ hD hx)) (fun he ↦ hz' (he.symm ▸ hw))⟩

/-- The two branches of Step 4 both gain two odd colors. -/
theorem improve_stars (hp : Partitions G F) (hD : D ⊆ U) (hd : Disjoint U W)
    (hdef : oddCount F U < W.card) (hdeg : ∀ w ∈ W, G.degree w < 2 * q)
    (hbig : ∀ w ∈ W, ∀ i, (∑ z ∈ D, (F i).degree z) + 2 * oddCount F U + 3 <
      degIn G D w) :
    ∃ F', Partitions G F' ∧ StarChanges U D W F F' 2 ∧ oddCount F' U = oddCount F U + 2 := by
  have hout : ∀ w ∈ W, w ∉ U := fun _ hw ↦ disjoint_right.mp hd hw
  have hchoose (w) (hw : w ∈ W) (i) := choose_star_edge (D := D) (U := U) (w := w) hp i
    (by have := hbig w hw i; omega)
  rcases hp.available_cases W (oddColors F U) hdef hdeg with
    ⟨w, hw, i, hi, hav⟩ | ⟨w, hw, w', hw', hne, i, hi, hav, hav'⟩
  · obtain ⟨x, hx, hz, j, hj, hji, he⟩ := hchoose w hw i
    refine ⟨_, hp.recolor (hp.2.1 j hj) hz hav,
      (star_change hD hx hw (hout w hw)).mono (by decide), ?_⟩
    rw [oddCount_recolor hp (hD hx) (hout w hw) hj hji he, if_neg hi]
  · obtain ⟨x, hx, hz, j, hj, hji, he⟩ := hchoose w hw i
    let B := recolor F i x w
    have hp' : Partitions G B := hp.recolor (hp.2.1 j hj) hz hav
    have hc : StarChanges U D W F B 1 := star_change hD hx hw (hout w hw)
    have hpar : oddCount B U = oddCount F U := by
      rw [oddCount_recolor hp (hD hx) (hout w hw) hj hji he, if_pos hi, add_zero]
    have hi' : i ∉ oddColors B U := by
      rw [oddColors_recolor hp (hD hx) (hout w hw) hj hji he, if_pos hi]
      simp [Ne.symm hji]
    have hn : w' ≠ x := fun e ↦ hout w' hw' (e.symm ▸ hD hx)
    have ha' : (B i).degree w' ≤ 1 := by
      unfold B
      rw [degree_recolor_off hn hne.symm]
      exact hav'
    have hlarge : (∑ z ∈ D, (B i).degree z) + 2 * (oddCount B U + 1) < degIn G D w' := by
      have := hc.counts i
      have := hbig w' hw' i
      omega
    obtain ⟨y, hy, hz', l, hl, hli, he'⟩ := choose_star_edge hp' i hlarge
    refine ⟨_, hp'.recolor (hp'.2.1 l hl) hz' ha', hc.trans (star_change hD hy hw'
      (hout w' hw')), ?_⟩
    rw [oddCount_recolor hp' (hD hy) (hout w' hw') hl hli he', if_neg hi', hpar]

/-- The remaining budget decreases by two on each repair. A final step may
overshoot the target by one. -/
theorem finish_stars {F : Fin q → SimpleGraph V} (hp : Partitions G F)
    (hD : D ⊆ U) (hd : Disjoint U W)
    (hg : g ≤ W.card) (hdeg : ∀ w ∈ W, G.degree w < 2 * q)
    (hbig : ∀ w ∈ W, ∀ i, (∑ z ∈ D, (F i).degree z) + 2 * g +
      (g + 1 - oddCount F U) + 5 < degIn G D w) :
    ∃ F', Partitions G F' ∧ StarChanges U D W F F' (g + 1 - oddCount F U) ∧
      g ≤ oddCount F' U := by
  by_cases hdone : g ≤ oddCount F U
  · exact ⟨F, hp, .refl _ _ _ _ _, hdone⟩
  obtain ⟨B, hb, hc, hpar⟩ := improve_stars hp hD hd (by omega) hdeg (by
    intro w hw i
    have := hbig w hw i
    omega)
  have hbig' : ∀ w ∈ W, ∀ i, (∑ z ∈ D, (B i).degree z) + 2 * g +
      (g + 1 - oddCount B U) + 5 < degIn G D w := by
    intro w hw i
    have := hbig w hw i
    have := hc.counts i
    omega
  obtain ⟨F', hp', hc', hdone'⟩ := finish_stars hb hD hd hg hdeg hbig'
  exact ⟨F', hp', (hc.trans hc').mono (by omega), hdone'⟩
termination_by g - oddCount F U
decreasing_by omega

end LinearArboricity
