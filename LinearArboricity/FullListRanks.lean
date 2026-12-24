import LinearArboricity.FullListEnds

/-! Lemma 6.1 on actual paths, with unsuppressed control sets, arbitrary
triple weights and all three types of codegree bounded by two. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles

open Nibble StageRanks Paths

attribute [local instance 2500] pointDec

universe u

/-- Each component, including an isolated vertex, supplies two path ends.
For each label j, the edges of A j are eligible unordered pairs. The
hypergraph may omit unused ends since the controls and triples are arbitrary
subsets. The graph of new joins is projected to the original vertices. -/
theorem full_rank_matching :
    ∃ H : ℝ, ∀ h μ : ℝ, H ≤ h → h^50 ≤ μ → μ ≤ exp h →
      ∀ (V : Type u) [Fintype V] (P : SimpleGraph V), IsLinearForest P →
      ∀ (n : ℕ) (A : Fin n → SimpleGraph (Paths.End P))
        (w : Link (Paths.End P) n → ℝ)
        (I : Type u) [Fintype I] (C : I → Finset (Point (Paths.End P) n)) (m : I → ℝ),
        (∀ j x y, (A j).Adj x y → ¬P.Reachable x.1 y.1) →
        Weighted A w C m h μ →
        ∃ S : Finset (Link (Paths.End P) n), S ⊆ triples A ∧ Matched vertices S ∧
          (∀ i, ((C i \ S.biUnion vertices).card : ℝ) ≤ 2*m i/h) ∧
          Set.InjOn (Sym2.map loc) (links S).edgeSet ∧
          IsLinearForest (P ⊔ project loc (links S)) := by
  obtain ⟨H,run⟩ := full_matching.{u}
  refine ⟨H,?_⟩
  intro h μ hh hm he V fV P hp n A w I fI C m ha hw
  have p : Paired (partners P) A :=
    ⟨fun x ↦ (one hp x).le,fun j x y h ↦
      ⟨active hp x,active hp y,fun hxy ↦ ha j x y h hxy.2⟩⟩
  obtain ⟨S,hs⟩ := run h μ hh hm he _ n _ A w I C m p hw
  have a : DistinctPaths (partners P) (links S) := by
    intro x y he
    obtain ⟨j,hj⟩ := (links_mem hs.subset s(x,y)).mp he
    exact p.ends _ _ _ (mem_triples.mp (hs.subset hj))
  exact ⟨S,hs.subset,hs.matching,hs.missed,(arranged hp).injective a hs.linear.1,
    (arranged hp).expand a hp (links_degree hs.subset hs.matching) hs.linear⟩

end LinearArboricity.Cycles
