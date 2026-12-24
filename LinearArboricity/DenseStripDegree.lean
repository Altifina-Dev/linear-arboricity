import LinearArboricity.DenseStrips

/-! Initial degrees of the template edges between layers. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

def positions (k : Layer) : Finset Layer :=
  univ.filter fun l => k.val + 1 = l.val ∨ l.val + 1 = k.val

lemma positions_card : ∀ k : Layer, (positions k).card =
    if k = 0 ∨ k = 21 then 1 else 2 := by decide

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} {H : SimpleGraph V}
  {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {μ δ : ℝ} {f : Frame U q n}
  {ω : Placement n} {P : Finset (Cell n)} {g : Job n → Label n}
  {j : Batch} {c a : Label n} {k l : Layer} {x y : V}

lemma strips_neighbors (H : SimpleGraph V) (f : Frame U q n) (ω : Placement n)
    (j : Batch) (c a : Label n) (k : Layer) :
    (strips H f ω (f.paint ω j c)).neighborFinset (strand f ω j c a k) ⊆
      (positions k).image (strand f ω j c a) := by
  intro y hy
  rw [SimpleGraph.mem_neighborFinset] at hy
  obtain ⟨l, b, rfl⟩ := strand_exists hy.1.1.2.2 ω j c
  obtain ⟨_, hs, rfl⟩ := strips_strand.mp hy
  exact mem_image.mpr ⟨l, mem_filter.mpr ⟨mem_univ _, hs⟩, rfl⟩

lemma strips_degree (H : SimpleGraph V) (f : Frame U q n) (ω : Placement n)
    (i : Fin q) (x : V) : (strips H f ω i).degree x ≤ 2 := by
  by_cases hx : x ∈ f.layers
  · obtain ⟨j, c, rfl⟩ := paint_exists f ω i
    obtain ⟨k, a, rfl⟩ := strand_exists hx ω j c
    refine (card_le_card (strips_neighbors H f ω j c a k)).trans (card_image_le.trans ?_)
    rw [positions_card]
    split <;> decide
  · rw [exterior_zero (L := strips H f ω i) (U := f.layers) (G := H)
      (fun _ _ h => h.1.1) hx]
    decide

lemma Clean.step (hc : Clean H f T I F ω j c a) (hs : consecutive k l) :
    H.Adj (strand f ω j c a k) (strand f ω j c a l) := by
  have he (k l : Layer) (h : k.val + 1 = l.val) :
      H.Adj (strand f ω j c a k) (strand f ω j c a l) := by
    let s : Fin 21 := ⟨k.val, by omega⟩
    have hk : k = s.castSucc := Fin.ext rfl
    have hl : l = s.succ := Fin.ext h.symm
    rw [hk, hl]
    exact hc.2.1 s
  exact hs.elim (he k l) (fun h => (he l k h).symm)

lemma Clean.degree (hc : Clean H f T I F ω j c a) (k : Layer) :
    (strips H f ω (f.paint ω j c)).degree (strand f ω j c a k) =
      if k = 0 ∨ k = 21 then 1 else 2 := by
  have he : (strips H f ω (f.paint ω j c)).neighborFinset (strand f ω j c a k) =
      (positions k).image (strand f ω j c a) := by
    refine Subset.antisymm (strips_neighbors _ _ _ _ _ _ _) ?_
    intro x hx
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
    have hs : consecutive k l := (mem_filter.mp hl).2
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
      (strips_strand.mpr ⟨hc.step hs, hs, rfl⟩)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he, card_image_of_injective _
    (strand_inj _ _ _ _ _), positions_card]

noncomputable def demand (U : Finset V) (T I : Fin q → Finset V)
    (F J : Fin q → SimpleGraph V) (i : Fin q) (x : V) : ℕ :=
  if x ∈ U then 2 - ((F i).degree x + (J i).degree x + weight (T i) (I i) x) else 0

lemma Rerouted.unmarked_eq [NeZero n] (hr : Rerouted H f T I F ω m μ δ P g)
    (hn : (c, a) ∉ P) (j : Batch) (k : Layer) :
    (strips H f ω (f.paint ω j c)).degree (strand f ω j c a k) =
    demand U T I F (internal H f T I F ω g) (f.paint ω j c) (strand f ω j c a k) := by
  let i := f.paint ω j c
  let x := strand f ω j c a k
  let J := internal H f T I F ω g i
  have hc : Clean H f T I F ω j c a :=
    clean_of_available (x := (c, a)) (fun h => hn (hr.covers h)) j
  have he : J.degree x = if k = 0 ∨ k = 21 then 1 else 0 := by
    have hu : J.degree x ≤ 1 := hr.matching i x
    split
    · rename_i h
      have hp : 0 < J.degree x := by
        apply (J.degree_pos_iff_exists_adj x).mpr
        unfold x
        rcases h with rfl | rfl
        · exact ⟨_, hc.tip g false⟩
        · exact ⟨_, hc.tip g true⟩
      omega
    · rename_i h
      apply Nat.eq_zero_of_not_pos
      intro hp
      obtain ⟨y, hy⟩ := (J.degree_pos_iff_exists_adj x).mp hp
      exact h (hr.unmarked_internal hn hy)
  obtain ⟨ho, hz⟩ := hc.ordinary k
  have ht := not_or.mp (mt mem_union.mpr ho)
  have hw : weight (T i) (I i) x = 0 := by
    unfold i x
    simp [weight, ht.1, ht.2]
  rw [hc.degree, demand, if_pos (f.subset (strand_mem _ _ _ _ _ _)), hz, hw, he]
  split <;> decide

end LinearArboricity.Dense.Template
