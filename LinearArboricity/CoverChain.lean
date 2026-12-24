import LinearArboricity.CoverProper

/-! Kempe chains at the ends of the uncolored edge. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Cover
universe u

variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {q : ℕ}
    {F : Fin q → SimpleGraph V} {x y z : V} {i j : Fin q}

lemma Proper.permute (p : Proper G F) (π : V → Equiv.Perm (Fin q))
    (h : ∀ i u v, (F (π u i)).Adj u v → π u i = π v i) :
    ∃ B, Proper G B ∧ ∀ i u, (B i).degree u = (F (π u i)).degree u := by
  let B : Fin q → SimpleGraph V := fun i =>
    { Adj := fun u v => (F (π u i)).Adj u v
      symm := fun u v e => by change (F (π v i)).Adj v u; rw [← h i u v e]; exact e.symm
      loopless := fun _ e => e.ne rfl }
  have hd : ∀ i u, (B i).degree u = (F (π u i)).degree u := by
    intro i u
    apply congrArg Finset.card
    ext v
    simp [B]
  have hm : ∀ i u, (B i).degree u ≤ 1 := fun i u => (hd i u).le.trans (p.degree _ _)
  refine ⟨B, ⟨⟨fun i => matching_forest (hm i), fun i u v e => p.part.2.1 (π u i) e,
    fun u v => ?_⟩, hm⟩, hd⟩
  constructor
  · intro e
    obtain ⟨i, hi, hu⟩ := (p.part.2.2 u v).mp e
    refine ⟨(π u).symm i, ?_, ?_⟩
    · change (F (π u ((π u).symm i))).Adj u v
      simpa using hi
    · intro j hj
      exact (π u).injective ((hu (π u j) hj).trans ((π u).apply_symm_apply _).symm)
  · rintro ⟨i, hi, _⟩
    exact p.part.2.1 (π u i) hi

lemma Proper.chain (p : Proper (eraseEdge G x y) F) (he : G.Adj x y)
    (hn : ¬ Colorable G q) (hx : (F i).degree x = 0) (hy : (F j).degree y = 0) :
    (F i ⊔ F j).Reachable x y := by
  by_contra h
  let P := (F i ⊔ F j).Reachable x
  let π := fun u => if P u then Equiv.refl (Fin q) else Equiv.swap i j
  have hc : ∀ k u v, (F (π u k)).Adj u v → π u k = π v k := by
    intro k u v e
    by_cases hr : (F i ⊔ F j).Adj u v
    · have hiff : P u ↔ P v :=
        ⟨fun h => h.trans hr.reachable, fun h => h.trans hr.reachable.symm⟩
      simp only [π, hiff]
    · have h1 : k ≠ i := by
        rintro rfl
        by_cases hu : P u
        · exact hr (Or.inl (by simpa [π, hu] using e))
        · exact hr (Or.inr (by simpa [π, hu] using e))
      have h2 : k ≠ j := by
        rintro rfl
        by_cases hu : P u
        · exact hr (Or.inr (by simpa [π, hu] using e))
        · exact hr (Or.inl (by simpa [π, hu] using e))
      simp only [π]
      split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  obtain ⟨B, hb, hd⟩ := p.permute π hc
  have h1 : P x := Reachable.rfl
  have h2 : ¬ P y := h
  have hix : π x i = i := by unfold π; rw [if_pos h1]; rfl
  have hiy : π y i = j := by unfold π; rw [if_neg h2, Equiv.swap_apply_left]
  apply hn
  exact hb.finish he (i := i) (by rw [hd, hix, hx]) (by rw [hd, hiy, hy])

lemma low_unique (hd : ∀ u, H.degree u ≤ 2)
    (hx : H.degree x < 2) (hy : H.degree y < 2) (hz : H.degree z < 2)
    (hxy : x ≠ y) (hxz : x ≠ z) (r : H.Reachable x y) (s : H.Reachable x z) : y = z := by
  let c := H.connectedComponentMk x
  let u : c := ⟨x, rfl⟩
  let v : c := ⟨y, ConnectedComponent.sound r.symm⟩
  let w : c := ⟨z, ConnectedComponent.sound s.symm⟩
  by_contra hyz
  have huv : u ≠ v := fun e => hxy (congrArg Subtype.val e)
  have huw : u ≠ w := fun e => hxz (congrArg Subtype.val e)
  have hvw : v ≠ w := fun e => hyz (congrArg Subtype.val e)
  have h3 : ({u, v, w} : Finset c).card = 3 := by simp [huv, huw, hvw]
  have hs : ({u, v, w} : Finset c) ⊆ univ.filter (fun t : c => H.degree t < 2) := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases ht with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  have := (card_le_card hs).trans (low_count hd c)
  omega

noncomputable local instance (priority := 2500) adjDec (L : SimpleGraph V) :
    DecidableRel L.Adj := fun _ _ => Classical.propDecidable _

lemma Proper.other (p : Proper G F) (hx : (F i).degree x = 0)
    (hy : (F j).degree y = 0) (hz : (F j).degree z = 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (r : (F i ⊔ F j).Reachable x y)
    (s : (F i ⊔ F j).Reachable x z) : y = z := by
  have h (u) : (F i ⊔ F j).degree u ≤ (F i).degree u + (F j).degree u := by
    have he : (F i ⊔ F j).neighborFinset u = (F i).neighborFinset u ∪
        (F j).neighborFinset u := by ext v; simp
    rw [← card_neighborFinset_eq_degree, he]
    exact card_union_le _ _
  refine low_unique (H := F i ⊔ F j) (x := x) (y := y) (z := z) (fun u => (h u).trans (Nat.add_le_add (p.degree i u) (p.degree j u)))
    ?_ ?_ ?_ hxy hxz r s
  · have := h x
    have := p.degree j x
    omega
  · have := h y
    have := p.degree i y
    omega
  · have := h z
    have := p.degree i z
    omega

end LinearArboricity.Cover
