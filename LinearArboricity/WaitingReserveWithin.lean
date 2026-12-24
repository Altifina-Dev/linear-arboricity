import LinearArboricity.WaitingReserveNumber

/-! Any random division respects the capacities, including those
vertices at which the two parts remain unsplit. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Fragments Links Scale Body Scores Directions

variable {V I U : Type*} [Fintype V] [Fintype I] {G : SimpleGraph V} {c : ℕ}
    {loc : I → V} {D : Input V I U}

noncomputable def piece (T : Finset V) (x : V) (b : Bool) (A : Half c) :=
  univ.filter fun i => (if x ∈ T then decide (i ∈ A.val) else false) = b

omit [Fintype V] in
lemma piece_card (T : Finset V) (x : V) (b : Bool) (A : Half c) :
    (piece T x b A).card = quota T c (x,b) := by
  by_cases hx : x ∈ T
  · have hh : (piece T x true A).card = c := by
      have he : piece T x true A = A.val := by ext; simp [piece,hx]
      exact he ▸ A.property
    have hu : (piece T x false A).card = c := by
      have he : piece T x false A = univ \ A.val := by ext; simp [piece,hx]
      rw [he,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,A.property]
      omega
    cases b <;> simp [quota,hx,hh,hu]
  · cases b <;> simp [piece,quota,hx]

lemma Numbering.within (n : Numbering G loc c) (y : V → Bool × Half c) (T : Finset V)
    (hp : ∀ i, D.place i = (loc i,n.part y i)) :
    Within D G T (n.side y) c := by
  rintro ⟨x,b⟩
  let R := usedAt G T (n.side y) (x,b)
  let E := D.used T (x,b)
  have he (i) (hi : i ∈ E) : loc i = x ∧ (if x ∈ T then n.part y i else false) = b := by
    have hh := (mem_filter.mp hi).2
    rw [hp,site] at hh
    obtain ⟨ha,hb⟩ := Prod.mk.inj hh
    exact ⟨ha,ha ▸ hb⟩
  have hs : R.disjSum E ⊆ positions G loc x :=
    disjSum_mono (filter_subset _ _) (fun i hi => pile_mem.mpr (he _ hi).1)
  rw [← card_disjSum,← piece_card T x b (y x).2]
  refine card_le_card_of_injOn (n.num x) ?_ ((n.injective x).mono hs)
  intro z hz
  rcases mem_disjSum.mp hz with ⟨u,hu,rfl⟩ | ⟨i,hi,rfl⟩
  · exact mem_filter.mpr ⟨mem_univ _,(Prod.mk.inj (mem_filter.mp hu).2).2⟩
  · obtain ⟨hi,hb⟩ := he _ hi
    unfold Numbering.part at hb
    rw [hi] at hb
    exact mem_filter.mpr ⟨mem_univ _,hb⟩

end LinearArboricity.Terminal.Project
