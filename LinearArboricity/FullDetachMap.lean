import LinearArboricity.FullDetachInput

/-! Transfer detachable-edge designations and classes through the embedding
in the regular supergraph. Recover the exact subset selected for detachment. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.Detach

universe u

variable {V U W : Type u} {G H : SimpleGraph V} {f : U → V} {Q : U → Prop}

variable {A B C D : Type u}

lemma map_fiber [DecidableEq C] [DecidableEq D]
    (S : Finset A) (i : A ↪ B) (j : C ↪ D) (x : A → C) (y : B → D)
    (hy : ∀ a, y (i a) = j (x a)) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ c, ((S.filter fun a ↦ x a = c).card : ℝ) ≤ t) (d : D) :
    (((S.map i).filter fun b ↦ y b = d).card : ℝ) ≤ t := by
  rw [filter_map,card_map]
  change ((S.filter fun a ↦ y (i a) = d).card : ℝ) ≤ t
  by_cases he : ∃ c, j c = d
  · obtain ⟨c,rfl⟩ := he
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h c)
    intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,
      j.injective ((hy a).symm.trans (mem_filter.mp ha).2)⟩
  · have hh : S.filter (fun a ↦ y (i a) = d) = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun a ha ↦
        he ⟨x a,(hy a).symm.trans (mem_filter.mp ha).2⟩
    rw [hh,card_empty,Nat.cast_zero]; exact ht

variable [Fintype V] [Fintype W] {E R : SimpleGraph V} {J K : SimpleGraph W}
    {x : Sym2 V → V} {cl : Sym2 V → Sym2 V} {d : ℕ} {ε : ℝ}

noncomputable local instance (priority := 2500) mapDec (L : SimpleGraph W) :
    DecidableRel L.Adj := fun _ _ ↦ Classical.propDecidable _

lemma mapped_edges (g : V ↪ W) (G : SimpleGraph V) :
    (G.map g).edgeFinset = G.edgeFinset.map g.sym2Map := by
  ext e
  simp only [mem_edgeFinset,edgeSet_map,Set.mem_image,mem_map]

theorem Marked.map (h : Marked G E x cl d ε) (he : 0 < ε)
    (g : V ↪ W) (hg : G ≤ J.comap g) :
    ∃ (y : Sym2 W → W) (c : Sym2 W → Sym2 W), Marked J (E.map g) y c d ε ∧
      (∀ e, y (g.sym2Map e) = g (x e)) ∧ ∀ e, c (g.sym2Map e) = g.sym2Map (cl e) := by
  let y := Function.extend g.sym2Map (g ∘ x) (fun e : Sym2 W ↦ e.out.1)
  let c := Function.extend g.sym2Map (g.sym2Map ∘ cl) id
  have hy (e) : y (g.sym2Map e) = g (x e) := g.sym2Map.injective.extend_apply _ _ _
  have hc (e) : c (g.sym2Map e) = g.sym2Map (cl e) := g.sym2Map.injective.extend_apply _ _ _
  refine ⟨y,c,⟨(map_le_iff_le_comap _ _ _).mpr (h.subset.trans hg),?_,?_,?_⟩,hy,hc⟩
  · intro e he
    rw [mapped_edges] at he
    obtain ⟨z,hz,rfl⟩ := mem_map.mp he
    rw [hy,Function.Embedding.sym2Map_apply,Sym2.mem_map]
    exact ⟨x z,h.designated z hz,rfl⟩
  · intro v
    rw [mapped_edges]
    exact map_fiber _ g.sym2Map g x y hy (by positivity) h.local_bound v
  · intro z
    rw [mapped_edges]
    exact map_fiber _ g.sym2Map g.sym2Map cl c hc (by positivity) h.class_bound z

omit [Fintype V] [Fintype W] in
lemma pullback (g : V ↪ W) (h : K ≤ E.map g) :
    ∃ R ≤ E, K = R.map g := by
  refine ⟨K.comap g,?_,le_antisymm ?_ (map_comap_le _ _)⟩
  · exact (comap_monotone g h).trans_eq (comap_map_eq _ _)
  · intro x y he
    obtain ⟨u,v,_,rfl,rfl⟩ := h he
    exact ⟨u,v,he,rfl,rfl⟩

omit [Fintype V] [Fintype W] in
lemma copy_delete (g : V ↪ W) (h : G ≤ J.comap g) (R : SimpleGraph V) :
    G \ R ≤ (J \ R.map g).comap g :=
  fun _ _ he ↦ ⟨h he.1,fun hn ↦ he.2 (map_adj_apply.mp hn)⟩

end LinearArboricity.Cycles.Detach
