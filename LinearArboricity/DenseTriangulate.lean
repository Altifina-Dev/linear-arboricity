import LinearArboricity.DenseEar

/-! Simultaneous triangulation of all cycles by alternating ear removals.
Each corner lies on at most three triangles and has at most four partners. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template.Polygon

variable {E : Type*} [fE : Fintype E] {π : Equiv.Perm E} {x y z u v : E} {A : Finset (Finset E)}

def Ears (π : Equiv.Perm E) : Prop :=
  ∀ x y, x ≠ y → (π x = y ∨ π y = x) →
    ∃ B, Triangulates π B ∧ (faces B x).card ≤ 1 ∧ (faces B y).card ≤ 2

omit [Fintype E] in
lemma Ears.exists (h : Ears π) : ∃ A, Triangulates π A := by
  by_cases hn : ∃ x, π x ≠ x
  · obtain ⟨x, hx⟩ := hn
    obtain ⟨A, hA, _⟩ := h x (π x) hx.symm (.inl rfl)
    exact ⟨A, hA⟩
  · push Not at hn
    refine ⟨∅, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp [faces]
    · intro u v huv
      left
      simp [common, faces, border_of_fixed (hn u) huv]

omit [Fintype E] in
private theorem ears_aux (π : Equiv.Perm E) (S : Finset E) (hS : ∀ u, π u ≠ u → u ∈ S) :
    Ears π := by
  intro x y hxy h
  have hx : π x ≠ x := by
    intro he
    rcases h with h | h
    · exact hxy (he.symm.trans h)
    · exact hxy (π.injective (he.trans h.symm))
  have ih := ears_aux (cut π x) (S.erase x) (by
    intro u hu
    exact mem_erase.mpr ⟨fun he => hu (he.symm ▸ cut_corner π x), hS u (cut_active hu)⟩)
  obtain ⟨z, hz⟩ : ∃ z, Neighbors π x y z := by
    rcases h with h | h
    · exact ⟨_, .inl ⟨h, rfl⟩⟩
    · exact ⟨_, .inr ⟨rfl, π.symm_apply_eq.mpr h.symm⟩⟩
  by_cases hyz : y = z
  · subst z
    have he : π.symm x = π x := by
      rcases hz with ⟨h, h'⟩ | ⟨h, h'⟩ <;> exact h'.trans h.symm
    have hy : cut π x y = y := hz.cuts.elim id id
    obtain ⟨A, hA⟩ := ih.exists
    exact ⟨A, hA.restore_pair he, by simp [hA.none (cut_corner π x)], by simp [hA.none hy]⟩
  · obtain ⟨A, hA, hy, hz'⟩ := ih y z hyz hz.cuts
    exact restore_ear hA hz hx hyz hy hz'
termination_by S.card
decreasing_by exact card_erase_lt_of_mem (hS _ hx)

theorem ears (π : Equiv.Perm E) : Ears π :=
  ears_aux π univ (fun u _ => mem_univ u)

theorem triangulate (π : Equiv.Perm E) : ∃ A, Triangulates π A := (ears π).exists

noncomputable def neighbors (π : Equiv.Perm E) (A : Finset (Finset E)) (u : E) :=
  univ.filter fun v => u ≠ v ∧ 0 < border π u v + (common A u v).card

lemma neighbors_symm : v ∈ neighbors π A u ↔ u ∈ neighbors π A v := by
  simp only [neighbors, mem_filter, mem_univ, true_and, border_symm π u v, common_symm A u v,
    ne_comm (a := u) (b := v)]

lemma neighbor_step (hx : π x ≠ x) (A : Finset (Finset E)) : π x ∈ neighbors π A x := by
  simp [neighbors, hx.symm, border]

lemma neighbor_face {t : Finset E} (ht : t ∈ A) (hx : x ∈ t) (hy : y ∈ t)
    (hne : x ≠ y) (π : Equiv.Perm E) : y ∈ neighbors π A x := by
  refine mem_filter.mpr ⟨mem_univ _, hne, ?_⟩
  have hh : 0 < (common A x y).card :=
    card_pos.mpr ⟨t, mem_filter.mpr ⟨mem_filter.mpr ⟨ht, hx⟩, hy⟩⟩
  omega

lemma Triangulates.neighbor_bound (h : Triangulates π A) (x : E) :
    (neighbors π A x).card ≤ 4 := by
  let S := neighbors π A x
  have hb : ∑ y ∈ S, border π x y ≤ 2 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun _ _ _ => Nat.zero_le _)) ?_
    simp_rw [border_at, sum_add_distrib]
    simp
  have hc : ∑ y ∈ S, (common A x y).card ≤ 6 := by
    have he (y) : (common A x y).card = ∑ t ∈ faces A x, if y ∈ t then 1 else 0 := by
      rw [← sum_filter]
      simp [common]
    simp_rw [he]
    rw [sum_comm]
    have ht (t) (ht : t ∈ faces A x) : (∑ y ∈ S, if y ∈ t then 1 else 0 : ℕ) ≤ 2 := by
      obtain ⟨ht, hx⟩ := mem_filter.mp ht
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      have hs : S.filter (· ∈ t) ⊆ t.erase x := by
        intro y hy
        obtain ⟨hy, hyt⟩ := mem_filter.mp hy
        exact mem_erase.mpr ⟨(mem_filter.mp hy).2.1.symm, hyt⟩
      exact (card_le_card hs).trans (by rw [card_erase_of_mem hx, h.triangles t ht])
    refine (sum_le_sum ht).trans ?_
    rw [sum_const, smul_eq_mul]
    have := h.few x
    omega
  have hh : ∑ y ∈ S, (border π x y + (common A x y).card) = S.card * 2 := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨hne, hp⟩ := (mem_filter.mp hy).2
    exact (h.twice x y hne).resolve_left hp.ne'
  rw [sum_add_distrib] at hh
  change S.card ≤ _
  omega

end LinearArboricity.Dense.Template.Polygon
