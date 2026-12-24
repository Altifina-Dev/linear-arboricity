import LinearArboricity.FullDetachStatements

/-! Lift the marked regular construction back to the original names for
the detachable edges, assigning a fresh degree-one vertex to each. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.Detach

universe u

variable {V W : Type u} [Fintype V] [Fintype W]
    {G E R : SimpleGraph V} {H : SimpleGraph W} {g : V ↪ W}
    {x : Sym2 V → V} {cl : Sym2 V → Sym2 V} {A : Finset (Finset V)}
    {θ ρ ε : ℝ} {d n q : ℕ}

variable {y : Sym2 W → W} {c : Sym2 W → Sym2 W}
    {F : Fin q → SimpleGraph W} {r : Fin q} {B M : SimpleGraph W}
    {T : Fin n → SimpleGraph W} {p : Sym2 W → Fin q}

noncomputable local instance (priority := 2500) builtDec (L : SimpleGraph W) :
    DecidableRel L.Adj := fun _ _ ↦ Classical.propDecidable _

omit [Fintype V] in
lemma Built.source (h : Built H (E.map g) y c (A.image (Finset.map g)) d θ
    (R.map g) F r B M T p) (hg : G ≤ H.comap g) :
    Host (G \ R) A d θ g (H \ R.map g) F r B M T := by
  have a := h.host
  refine ⟨copy_delete g hg R,a.sub,a.unique,a.receiver,a.decompose,a.separate,
    a.matching,?_,a.degree,a.lists,a.inside,a.ends,a.covers⟩
  intro X hx
  have he := a.coverage (X.map g) (mem_image_of_mem _ hx)
  rw [card_map,filter_map,card_map] at he
  exact he

lemma Built.make (h : Built H (E.map g) y c (A.image (Finset.map g)) d θ
    (R.map g) F r B M T p) (ht : θ < 1 / 10) (hg : G ≤ H.comap g) (hr : R ≤ E)
    (hy : ∀ e, y (g.sym2Map e) = g (x e)) (hc : ∀ e, c (g.sym2Map e) = g.sym2Map (cl e)) :
    ∃ (F' : Fin q → SimpleGraph (W ⊕ Edge R)) (r' : Fin q)
      (B' M' : SimpleGraph (W ⊕ Edge R)) (n' : ℕ) (T' : Fin n' → SimpleGraph (W ⊕ Edge R)),
      Witness G E x cl A d θ R g H F' r' B' M' T' := by
  let a := fun e : Edge R ↦ g (x e)
  let paint := fun e : Edge R ↦ p (g.sym2Map e)
  let Q := fun i e ↦ paint e = i
  have hm (e : Edge R) : g.sym2Map e ∈ (R.map g).edgeFinset := by
    rw [mapped_edges]
    exact mem_map.mpr ⟨e,e.property,rfl⟩
  have ha (e) : paint e ≠ r := h.avoid _ (hm e)
  have room i v : (F i).degree v + (univ.filter fun e ↦ a e = v ∧ paint e = i).card ≤ 2 := by
    refine le_trans (Nat.add_le_add_left ?_ _) (h.room i v)
    refine card_le_card_of_injOn (fun e ↦ g.sym2Map e.val) ?_ ?_
    · intro e he
      obtain ⟨_,hx,hi⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨hm e,(hy _).trans hx,hi⟩
    · exact fun _ _ _ _ he ↦ Subtype.ext (g.sym2Map.injective he)
  have host := augment_host (h.source hg) ht a paint ha room
  refine ⟨_,r,_,_,n,_,hr,hg,host,?_,?_,?_,?_⟩
  · obtain ⟨C,hC,hs⟩ := h.index
    exact ⟨_,augment_index hC a Q,fun i ↦ map_monotone _ (hs i)⟩
  · rintro _ _ ⟨u,v,he,rfl,rfl⟩
    apply old_adj.mpr
    exact h.kept ⟨map_adj_apply.mpr he.1,fun h' ↦ he.2 (map_adj_apply.mp h')⟩
  · exact fun e he ↦ ha e he.2
  · intro i e e' he h₁ h₂
    have hh := h.distinct _ (hm e) _ (hm e') (by rw [hc,hc,he]) (h₁.2.trans h₂.2.symm)
    exact Subtype.ext (g.sym2Map.injective hh)

end LinearArboricity.Cycles.Detach
