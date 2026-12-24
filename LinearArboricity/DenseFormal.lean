import LinearArboricity.DenseFan

/-! Forest verification for the first stage of v44 §5.2. The same
argument applies with and without the formal edge for the prescribed pair. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense

universe u

variable {V : Type u} [Fintype V] {P H : SimpleGraph V} {q : ℕ} {U X S : Finset V}
  {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {p : Fin q → V → V}
  {a : V → V → Fin q}

lemma linear_of_matching (hd : ∀ x ∈ X, P.degree x ≤ 2)
    (hl : ∀ x ∉ X, P.degree x ≤ 1) (hm : ∀ x ∈ X, degIn P X x ≤ 1) :
    IsLinearForest P := by
  have hb (x) : P.degree x ≤ 2 := by
    by_cases h : x ∈ X
    · exact hd x h
    · exact (hl x h).trans (by decide)
  refine ⟨?_, hb⟩
  intro x w hw
  have hreach (y) (hy : P.Reachable x y) : y ∈ X := by
    by_contra hn
    have := saturated hb hw hy
    have := hl y hn
    omega
  have hs : P.neighborFinset x ⊆ X := by
    intro y hy
    exact hreach y ((P.mem_neighborFinset x y).mp hy).reachable
  have he : degIn P X x = P.degree x := by rw [degIn, inter_eq_left.mpr hs]; rfl
  have := saturated hb hw .rfl
  have := hm x (hreach _ .rfl)
  omega

structure EndsReady (P : SimpleGraph V) (X T I : Finset V) : Prop where
  filled : ∀ x ∈ X, P.degree x + weight T I x = 2
  leaves : ∀ x ∉ X, P.degree x ≤ 1 ∧ (x ∈ T ∪ I → P.degree x = 0)
  matching : ∀ x ∈ X, degIn P X x ≤ 1 ∧ (x ∈ T ∪ I → degIn P X x = 0)

lemma expand_ready (hf : Matchings (interior H X) F T I)
    (hv : Valid H U T I p) (ha : Assigned X (targets H X) (need F T I) T I a) (i : Fin q) :
    EndsReady (expand H X F a i) X (T i) (I i) := by
  refine ⟨fun _ h => expand_inside hf hv ha i h, fun _ h => expand_outside hf ha i h, ?_⟩
  intro x hx
  have he : (expand H X F a i).neighborFinset x ∩ X = (F i).neighborFinset x := by
    ext y
    by_cases hy : y ∈ X
    · simp [expand, hx, hy]
    · have hnot : ¬ (F i).Adj x y := fun h => hy (hf.1.2.1 i h).2.2
      simp [hy, hnot]
  have hdeg : degIn (expand H X F a i) X x = (F i).degree x := congrArg Finset.card he
  rw [hdeg]
  exact hf.2 i x

variable {A B : Finset V} {x y : V}

lemma EndsReady.linear (h : EndsReady P X A B) : IsLinearForest P :=
  linear_of_matching (fun v hv => Nat.le.intro (h.filled v hv))
    (fun v hv => (h.leaves v hv).1) (fun v hv => (h.matching v hv).1)

lemma EndsReady.no_pair (h : EndsReady P X A B) (hx : x ∈ A) (hy : y ∈ A) : ¬ P.Adj x y := by
  intro hxy
  have hin (x y) (hx : x ∈ A) (ha : P.Adj x y) : x ∈ X := by
    by_contra hn
    have := (h.leaves x hn).2 (mem_union_left _ hx)
    have := (P.degree_pos_iff_exists_adj x).mpr ⟨y, ha⟩
    omega
  have hpos : 0 < degIn P X x := card_pos.mpr
    ⟨y, mem_inter.mpr ⟨(P.mem_neighborFinset x y).mpr hxy, hin y x hy hxy.symm⟩⟩
  exact hpos.ne' ((h.matching x (hin x y hx hxy)).2 (mem_union_left _ hx))

lemma EndsReady.formal (h : EndsReady P X A B) (hx : x ∈ A) (hy : y ∈ A)
    (hne : x ≠ y) : IsLinearForest (addEdge P x y) := by
  have he (v) : increment x y v = 0 ∨ increment x y v = 1 ∧ v ∈ A ∪ B := by
    unfold increment
    split
    · rename_i h
      rcases h with rfl | rfl
      · exact .inr ⟨rfl, mem_union_left _ hx⟩
      · exact .inr ⟨rfl, mem_union_left _ hy⟩
    · exact .inl rfl
  have hdeg := degree_increment hne (h.no_pair hx hy)
  refine linear_of_matching (X := X) ?_ ?_ ?_
  · intro v hv
    rw [hdeg]
    have hfill := h.filled v hv
    rcases he v with he | ⟨he, ha⟩
    · omega
    · have hpos : 0 < weight A B v := by
        unfold weight
        rcases mem_union.mp ha with ha | hb
        · rw [if_pos ha]
          omega
        · rw [if_pos hb]
          omega
      omega
  · intro v hv
    rw [hdeg]
    obtain ⟨hl, hz⟩ := h.leaves v hv
    rcases he v with he | ⟨he, ha⟩
    · omega
    · rw [hz ha, he]
  · intro v hv
    have hu : (P.neighborFinset v \ X).card ≤ ((addEdge P x y).neighborFinset v \ X).card := by
      refine card_le_card fun z hz => ?_
      obtain ⟨ha, hn⟩ := mem_sdiff.mp hz
      exact mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((addEdge_adj _ _ _ _ _).mpr (.inl ((P.mem_neighborFinset _ _).mp ha))), hn⟩
    have := degIn_add_out P X v
    have := degIn_add_out (addEdge P x y) X v
    have := hdeg v
    obtain ⟨hl, hz⟩ := h.matching v hv
    rcases he v with he | ⟨he, ha⟩
    · omega
    · have := hz ha
      omega

end LinearArboricity.Dense
