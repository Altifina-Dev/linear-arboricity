import LinearArboricity.CoverVizing

/-! The matching construction leaves few blocked neighbors even
before deletions. The same receiver then works in any intervening
subgraph, where the neighborhood tests are taken anew. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cover
universe u

variable {V : Type u} [Fintype V] {d : ℕ} {G M : SimpleGraph V}
  {A : Finset (Finset V)} {Z : Finset V} {T : Finset (V × V)}

lemma initial_interval_of_near (hd : Large d) (hreg : G.IsRegularOfDegree d)
    (ha : ExteriorFamily A d) (m : Near G M A d) :
    ∃ B N X, B ⊔ N ≤ G ∧ ∀ H ≤ G, B ⊔ N ≤ H → Initial H A d B N X := by
  obtain ⟨Z, p⟩ := exists_pool M m.matching hd hreg ha
  obtain ⟨T, a⟩ := attach hd hreg m p
  let X := missed M ∪ Z
  let B := join (Cycles.keep M (· ∈ Z)) T
  let N := Cycles.keep M (· ∉ Z)
  have he : B ⊔ N = join M T := by
    ext x y
    rw [SimpleGraph.sup_adj]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h.1
      · exact Or.inr h
      · exact Or.inl h.1
    · rintro (h | h)
      · by_cases hx : x ∈ Z
        · exact Or.inl (Or.inl ⟨h, hx, p.pair x y h hx⟩)
        · exact Or.inr ⟨h, hx, fun hy => hx (p.pair y x h.symm hy)⟩
      · exact Or.inl (Or.inr h)
  have hc : ∀ x, x ∈ N.support ↔ x ∉ X := by
    intro x
    constructor
    · rintro ⟨y, hy⟩ hx
      rcases mem_union.mp hx with hm | hz
      · exact mem_missed.mp hm ⟨y, hy.1⟩
      · exact hy.2.1 hz
    · intro hx
      have hh := not_or.mp (mt mem_union.mpr hx)
      obtain ⟨y, hy⟩ := not_not.mp (mt mem_missed.mpr hh.1)
      exact ⟨y, hy, hh.2, fun hz => hh.2 (p.pair y x hy.symm hz)⟩
  refine ⟨B,N,X,he.le.trans (a.sub m.sub),fun H hH hs => ?_⟩
  refine ⟨hs, he.symm ▸ a.linear m.matching T (Subset.refl _),
    fun x => (a.spanning x).trans (SimpleGraph.degree_le_of_le he.ge), ?_, ?_, fun x =>
      (SimpleGraph.degree_le_of_le (Cycles.keep_le M (· ∉ Z))).trans (m.matching x), hc, ?_⟩
  · intro x y h
    exact (a.no_adj_high m.matching (he.le h)).imp
      (fun hh => (SimpleGraph.degree_le_of_le he.le).trans hh)
      (fun hh => (SimpleGraph.degree_le_of_le he.le).trans hh)
  · apply Set.disjoint_left.mpr
    rintro x ⟨y, h⟩ hn
    apply (hc x).mp hn
    rcases h with h | ⟨_, h | h⟩
    · exact mem_union_right _ h.2.1
    · exact mem_union_left _ (a.edge _ h).1
    · exact mem_union_right _ (a.edge _ h).2.2.1
  · have hb (S) (hs : S ∈ given G A) :
        ((S ∩ X).card : ℝ) ≤ (1 + S.card / (d : ℝ)) * ((log d)^4 + 2*(log d)^6) := by
      have hu : ((S ∩ X).card : ℝ) ≤ (S ∩ missed M).card + ((S ∩ Z).card : ℝ) := by
        unfold X
        rw [inter_union_distrib_left]
        exact_mod_cast card_union_le _ _
      linarith only [hu,m.bound S hs,p.small S hs]
    have hl := hd.power.2
    have hpow : 2*((log d)^4 + 2*(log d)^6) ≤ (log d)^8 := by
      linarith only [hl.1,hl.2,(show 0 ≤ (log d)^4 by positivity)]
    intro S hS
    rcases mem_union.mp hS with hS | hS
    · exact (hb S (mem_union_left _ hS)).trans (mul_le_mul_of_nonneg_left
        (by linarith only [hpow,(show 0 ≤ (log d)^8 by positivity)]) (by positivity))
    obtain ⟨v,_,rfl⟩ := mem_image.mp hS
    have hu : H.neighborFinset v ⊆ G.neighborFinset v := fun _ h =>
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (hH ((SimpleGraph.mem_neighborFinset _ _ _).mp h))
    have hg := hb (G.neighborFinset v) (mem_union_right _ (mem_image_of_mem _ (mem_univ v)))
    rw [SimpleGraph.card_neighborFinset_eq_degree,hreg v,div_self hd.pos.ne',one_add_one_eq_two] at hg
    refine le_trans (Nat.cast_le.mpr (card_le_card (inter_subset_inter hu (Subset.refl _))))
      ((hg.trans hpow).trans ?_)
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))

theorem initial_interval (hd : Large d) (hg : G.IsRegularOfDegree d) (ha : ExteriorFamily A d) :
    ∃ B N X, B ⊔ N ≤ G ∧ ∀ H ≤ G, B ⊔ N ≤ H → Initial H A d B N X := by
  obtain ⟨F,hF⟩ := vizing (G := G) (d := d) (fun v => (hg v).le)
  obtain ⟨M,hM⟩ := near_matching (pack_of_proper hg hF.part hF.degree) hd hg ha
  exact initial_interval_of_near hd hg ha hM

end LinearArboricity.Cover
