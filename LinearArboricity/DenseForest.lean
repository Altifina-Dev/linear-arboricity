import LinearArboricity.DensePairing

/-! Endpoint and cycle facts for the gluing argument in v44 §5. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense

universe u

variable {V : Type u} [Fintype V] {H : SimpleGraph V} {x y : V}

lemma degree_component (c : H.ConnectedComponent) (v : c) :
    c.toSimpleGraph.degree v = H.degree v := by
  have hsub : H.neighborSet v.val ⊆ c.supp :=
    fun _ hadj => (c.mem_supp_congr_adj hadj).mp v.property
  exact SimpleGraph.degree_induce_of_neighborSet_subset (v := v) hsub

lemma component_deficit (h : IsLinearForest H) (c : H.ConnectedComponent) :
    ∑ y : c, (2 - H.degree y) = 2 := by
  have hedges := (h.1.isTree_connectedComponent c).card_edgeFinset
  have hsum : ∑ y : c, H.degree y = 2 * c.toSimpleGraph.edgeFinset.card := by
    simp_rw [← degree_component c]
    exact c.toSimpleGraph.sum_degrees_eq_twice_card_edges
  rw [sum_tsub_distrib univ (fun (y : c) _ => h.2 y.val), hsum, sum_const, card_univ,
    smul_eq_mul]
  omega

lemma reaches_leaf (h : IsLinearForest H) (x : V) :
    ∃ y, H.Reachable x y ∧ H.degree y < 2 := by
  let c := H.connectedComponentMk x
  by_contra! hnone
  have hz : ∑ y : c, (2 - H.degree y) = 0 := by
    refine sum_eq_zero fun y _ => Nat.sub_eq_zero_of_le ?_
    exact hnone y (c.reachable_of_mem_supp (show x ∈ c.supp from rfl) y.property)
  rw [component_deficit h] at hz
  contradiction

lemma other_endpoint (h : IsLinearForest H) (hx : H.degree x = 1) :
    ∃! y, y ≠ x ∧ H.Reachable x y ∧ H.degree y = 1 := by
  let c := H.connectedComponentMk x
  let a : c := ⟨x, rfl⟩
  let B := univ.erase a
  let f := fun y : c => 2 - H.degree y
  have ha : f a = 1 := by simp [f, a, hx]
  have hb : ∑ y ∈ B, f y = 1 := by
    have hs : ∑ y : c, f y = 2 := component_deficit h c
    rw [← add_sum_erase _ _ (mem_univ a), ha] at hs
    unfold B
    omega
  obtain ⟨b, hb', hbpos⟩ : ∃ b ∈ B, f b ≠ 0 := by
    by_contra! hz
    exact (by decide : (0 : ℕ) ≠ 1) ((sum_eq_zero hz).symm.trans hb)
  have he := hb
  rw [← add_sum_erase B _ hb'] at he
  have hb1 : f b = 1 := by omega
  refine ⟨b.val, ⟨fun h => (mem_erase.mp hb').1 (Subtype.ext h),
    c.reachable_of_mem_supp a.property b.property, ?_⟩, ?_⟩
  · unfold f at hb1
    omega
  · rintro y ⟨hne, hr, hy⟩
    let z : c := ⟨y, SimpleGraph.ConnectedComponent.sound hr.symm⟩
    by_contra hne'
    have hz : z ∈ B.erase b := by
      exact mem_erase.mpr ⟨fun e => hne' (congrArg Subtype.val e),
        mem_erase.mpr ⟨fun e => hne (congrArg Subtype.val e), mem_univ _⟩⟩
    have hfz : f z = 1 := by simp [f, z, hy]
    have hle : f z ≤ ∑ j ∈ B.erase b, f j :=
      single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hz
    omega

private lemma cycle_neighbors (hdeg : ∀ z, H.degree z ≤ 2)
    {w : H.Walk x x} (hw : w.IsCycle) :
    H.neighborFinset x = {w.snd, w.penultimate} := by
  symm
  apply eq_of_subset_of_card_le
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset]
    rcases mem_insert.mp hy with rfl | hy
    · exact w.adj_snd hw.not_nil
    · rw [mem_singleton.mp hy]
      exact (w.adj_penultimate hw.not_nil).symm
  · rw [card_pair hw.snd_ne_penultimate]
    exact hdeg x

/-- In a graph of maximum degree two, the whole component of a cycle is
saturated. Rotate the cycle as we move along a walk in this component. -/
theorem saturated (hdeg : ∀ z, H.degree z ≤ 2)
    {w : H.Walk x x} (hw : w.IsCycle) (hy : H.Reachable x y) : H.degree y = 2 := by
  have hall : ∃ p : H.Walk y y, p.IsCycle := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at hy
    induction hy with
    | refl => exact ⟨w, hw⟩
    | @tail a b _ hab ih =>
      obtain ⟨p, hp⟩ := ih
      have hb : b ∈ H.neighborFinset a := (H.mem_neighborFinset a b).mpr hab
      rw [cycle_neighbors hdeg hp] at hb
      have hbs : b ∈ p.support := by
        rcases mem_insert.mp hb with rfl | hb
        · exact p.getVert_mem_support _
        · rw [mem_singleton.mp hb]
          exact p.getVert_mem_support _
      exact ⟨_, hp.rotate hbs⟩
  obtain ⟨p, hp⟩ := hall
  rw [← SimpleGraph.card_neighborFinset_eq_degree, cycle_neighbors hdeg hp,
    card_pair hp.snd_ne_penultimate]

end LinearArboricity.Dense
