import LinearArboricity.CutTransferZoneCount

/-! Simultaneous construction of all prescribed connections and all remaining paths. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U I : Type*} [Fintype U] [Fintype I] [Nonempty U] {E : U → U → Prop}
    {ζ t : ℝ} {w : I → ℕ} {S : I → Finset U}

namespace Zones

variable {T : Zone ζ → Finset U} {x y : I → U}

omit [Fintype U] [Nonempty U] in
theorem within {L : I → List (Finset U)} {P : I → List U}
    (he : Ends (ends T) x y) (hl : ∀ i, L i = connections T ∨ L i = (connections T).dropLast)
    (hp : Complete E x y L P) :
    occupied x y P ⊆ univ.biUnion T := by
  have hn : ends T ⊆ univ.biUnion T := by
    intro u hu
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨.inr i, mem_univ _, hi⟩
  intro u hu
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hu
  simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | hi | rfl
  · exact hn (he.left _)
  · obtain ⟨A, hA, hu⟩ := route_vertex (hp.1 i).1 hi
    have hh : A ∈ connections T := by
      rcases hl i with h | h <;> rw [h] at hA
      · exact hA
      · exact List.dropLast_subset _ hA
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hh
    exact mem_biUnion.mpr ⟨.inl j, mem_univ _, hu⟩
  · exact hn (he.right _)

theorem fill (a : Zones E ζ t T) (h : ArcHypotheses E ζ t) (hm : Mixing ζ)
    (he : Ends (ends T) x y) (hx : entry T ⊆ univ.image x) (hy : exit T ⊆ univ.image y) :
    ∃ (L : I → List (Finset U)) (P : I → List U),
      Complete E x y L P ∧ occupied x y P ⊆ univ.biUnion T ∧
      ∃ (k : ℕ) (Y : Fin k → Finset U) (f : ∀ j, exit T ≃ rowAt (exit T) (entry T) Y j),
        PartitionRows (occupied x y P)ᶜ (exit T) (entry T) Y ∧
        (∀ u : exit T, (f 0 u : U) = u) ∧ (∀ i ≤ k, ∀ u : exit T, E (f i u) (f (i+1) u)) ∧
        Function.Injective (fun p : exit T × Fin (k+2) ↦ (f p.2 p.1 : U)) ∧
        ∀ u : U, u ∈ (occupied x y P)ᶜ ∪ exit T ∪ entry T ↔
          ∃ b : exit T, ∃ i : Fin (k+2), (f i b : U) = u := by
  have hp := hm.pos
  have h₁ : (entry T).card = widthAt (Fintype.card U) ζ 40 := a.size (.inr (.inr 0))
  have h₂ : 0 < (entry T).card := by
    have hh := (h.layer_fraction h₁.ge).1
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hh
  have hi := (card_le_card hx).trans (card_image_le.trans (card_univ (α := I)).le)
  obtain ⟨Q, hQ⟩ := a.connect h hm he (fun _ ↦ connections T) (fun _ ↦ Or.inl rfl)
  have hn := card_le_univ (occupied x y Q)
  rw [hQ.count, sum_const, card_univ, smul_eq_mul] at hn
  obtain ⟨L, hl, hd⟩ := lengths_mod h₂ hi (connections T)
    (by rw [connections, List.length_ofFn]; exact Nat.ceil_pos.mpr (by positivity)) hn
  obtain ⟨P, hP⟩ := a.connect h hm he L hl
  have hs := within he hl hP
  obtain ⟨k,Y,f,_,hr⟩ := a.return_paths h hm (A := (occupied x y P)ᶜ) (by simpa using hs)
    (by
      rw [compl_compl]
      exact hy.trans fun u hu ↦ by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hu
        exact (occupied_ends x y P i).2)
    (by
      rw [compl_compl]
      exact hx.trans fun u hu ↦ by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hu
        exact (occupied_ends x y P i).1)
    (by rw [card_compl, hP.count, ← h₁]; exact hd)
  exact ⟨L, P, hP, hs, k, Y, f, hr⟩

end Zones
end LinearArboricity.Cut
