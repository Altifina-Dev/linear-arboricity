import LinearArboricity.BodyWeights

/-! Side masses and the normalized cut lower bound for each expander. -/

open Finset SimpleGraph LinearArboricity.Scale
open scoped Classical

namespace LinearArboricity.Body
universe u

variable {V : Type u} [Fintype V] {J : SimpleGraph V} {d : ℕ} {X Y : Finset V}

lemma cut_eq_between (hd : Disjoint X Y) (hu : X ∪ Y = verts J) :
    cutSize J X = between J X Y := by
  refine sum_congr rfl fun v _ => ?_
  unfold degIn
  congr 1
  ext y
  simp only [mem_sdiff, mem_inter, mem_neighborFinset]
  constructor
  · intro h
    have hh : y ∈ verts J := mem_verts.mpr ⟨v, h.1.symm⟩
    rw [← hu] at hh
    exact ⟨h.1, (mem_union.mp hh).resolve_left h.2⟩
  · intro h
    exact ⟨h.1, disjoint_right.mp hd h.2⟩

lemma between_degree (h : ∀ x ∈ X, ∀ y, J.Adj x y → y ∈ Y) :
    between J X Y = ∑ x ∈ X, J.degree x := by
  refine sum_congr rfl fun x hx => ?_
  have hh : J.neighborFinset x ⊆ Y := fun y hy => h x hx y ((mem_neighborFinset _ _ _).mp hy)
  rw [degIn, inter_eq_left.mpr hh, card_neighborFinset_eq_degree]

lemma Expander.parts (e : Expander J d) :
    ∃ X Y, Disjoint X Y ∧ X ∪ Y = verts J ∧ Sides J X ∧
      ∑ v ∈ X, share d J v = weight d J / 2 ∧ ∑ v ∈ Y, share d J v = weight d J / 2 := by
  obtain ⟨S, hs⟩ := e.sides
  let X := verts J ∩ S
  let Y := verts J \ S
  have hd : Disjoint X Y := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h').2 (mem_inter.mp h).2
  have hu : X ∪ Y = verts J := by
    ext v
    simp only [X, Y, mem_union, mem_sdiff, mem_inter]
    tauto
  have hx : between J X Y = ∑ x ∈ X, J.degree x :=
    between_degree fun x h y hy => mem_sdiff.mpr
      ⟨mem_verts.mpr ⟨x, hy.symm⟩, (hs _ _ hy).mp (mem_inter.mp h).2⟩
  have hy : between J Y X = ∑ x ∈ Y, J.degree x :=
    between_degree fun x h y hy => mem_inter.mpr
      ⟨mem_verts.mpr ⟨x, hy.symm⟩, (hs _ _ hy.symm).mpr (mem_sdiff.mp h).2⟩
  have hh : ∑ v ∈ X, share d J v = ∑ v ∈ Y, share d J v := by
    unfold share
    rw [← sum_div, ← sum_div, ← Nat.cast_sum, ← Nat.cast_sum, ← hx, ← hy, between_comm]
  have hw := weight_verts d J
  rw [← hu, sum_union hd] at hw
  refine ⟨X, Y, hd, hu, ?_, by linarith only [hh, hw], by linarith only [hh, hw]⟩
  intro u v he
  simp only [X, mem_inter, mem_verts, show u ∈ J.support from ⟨v, he⟩,
    show v ∈ J.support from ⟨u, he.symm⟩, true_and]
  exact hs u v he

lemma Expander.scaled (e : Expander J d) (h : Ready d) (hg : Bounded J d)
    (hd : Disjoint X Y) (hu : X ∪ Y = verts J) (hc : X.card ≤ Y.card) :
    (∑ v ∈ X, share d J v) / L2 d ^ 2100 ≤ (cutSize J X : ℝ) / ((d : ℝ) - 1) := by
  have hs : ∑ v ∈ X, (J.degree v : ℝ) ≤ (X.card : ℝ) * d := by
    simpa [nsmul_eq_mul] using sum_le_sum (s := X) (fun v _ =>
      (show (J.degree v : ℝ) ≤ d by exact_mod_cast (hg v).le))
  have he := e.expand X Y hd hu hc
  unfold rate at he
  unfold share
  rw [← sum_div, div_right_comm]
  apply div_le_div_of_nonneg_right _ h.denom.le
  refine (div_le_div_of_nonneg_right hs (pow_nonneg h.pos.le _)).trans ?_
  rw [mul_comm, mul_div_right_comm]
  exact he

lemma Expander.ratio (e : Expander J d) (h : Ready d) (hg : Bounded J d)
    (hd : Disjoint X Y) (hu : X ∪ Y = verts J) :
    min (∑ v ∈ X, share d J v) (∑ v ∈ Y, share d J v) / L2 d ^ 2100 ≤
      (cutSize J X : ℝ) / ((d : ℝ) - 1) := by
  rcases le_total X.card Y.card with hc | hc
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) (pow_nonneg h.pos.le _)).trans
      (e.scaled h hg hd hu hc)
  · have hu' := (union_comm Y X).trans hu
    rw [cut_eq_between hd hu, between_comm, ← cut_eq_between hd.symm hu']
    exact (div_le_div_of_nonneg_right (min_le_right _ _) (pow_nonneg h.pos.le _)).trans
      (e.scaled h hg hd.symm hu' hc)

end LinearArboricity.Body
