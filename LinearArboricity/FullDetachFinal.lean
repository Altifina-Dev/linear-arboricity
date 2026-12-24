import LinearArboricity.FullDetachOpen

/-! Restore the original graph and its class conditions. The receiver
only gains edges between old vertices, so every leaf keeps its color. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.Detach

universe u

variable {V W : Type u} [Fintype V] [Fintype W]
    {G E R : SimpleGraph V} {H : SimpleGraph W} {g : V ↪ W}
    {x : Sym2 V → V} {cl : Sym2 V → Sym2 V} {A : Finset (Finset V)}
    {θ ρ ε : ℝ} {d n q : ℕ}

omit [Fintype W] in
lemma graph_copy (hg : G ≤ H.comap g) (R : SimpleGraph V) (x : Sym2 V → V) :
    graph G R x ≤ (larger H g R x).comap (both g (Edge R)) := by
  rintro (v|e) (w|e') h
  · exact copy_delete g hg R h
  · exact ⟨congrArg g h.1,trivial⟩
  · exact ⟨congrArg g h.1,trivial⟩
  · exact (fresh_adj h).elim

variable {F : Fin q → SimpleGraph (W ⊕ Edge R)} {r : Fin q}
    {B M D : SimpleGraph (W ⊕ Edge R)} {T : Fin n → SimpleGraph (W ⊕ Edge R)}

lemma Witness.outside (h : Witness G E x cl A d θ R g H F r B M T) (e : Edge R) :
    Sum.inr e ∉ M.support := by
  rintro ⟨v,hv⟩
  have hm : M ≤ F r := by rw [h.host.decompose]; exact le_sup_right
  have hh := h.host.sub r (hm hv)
  cases v
  · have he := hh.1
    dsimp at he
    exact h.avoid e (by rw [he]; exact (hm hv).symm)
  · exact fresh_adj hh

theorem Witness.finish (h : Witness G E x cl A d θ R g H F r B M T)
    (hE : E ≤ G) (hp : Partitions (larger H g R x) (move F r D)) (hs : D.support ⊆ M.support)
    (hc : ∀ U ∈ A, θ / 200 * U.card ≤
      ((U.filter fun x ↦ (move F r D r).degree ((g.trans (old (Edge R))) x) ≤ 1).card : ℝ)) :
    ∃ (L : Fin q → SimpleGraph (V ⊕ Edge R)) (s : Fin q), Conclusion G E x cl A θ R L s := by
  let j := both g (Edge R)
  have he (e : Edge R) : ¬ D.Adj (.inl (g (x e))) (.inr e) := fun h' ↦
    h.outside e (hs ⟨_,h'.symm⟩)
  have hu (e : Edge R) (i) : (move F r D i).Adj (.inl (g (x e))) (.inr e) ↔
      (F i).Adj (.inl (g (x e))) (.inr e) := by
    by_cases h : i = r <;> simp [move,h,he e]
  refine ⟨_,r,h.subset,hp.restrict j (graph_copy h.copy R x),?_,?_,?_,?_⟩
  · intro U hU
    refine (hc U hU).trans (Nat.cast_le.mpr (card_le_card ?_))
    intro v hv
    obtain ⟨hv,hh⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hv,(degree_restrict_le _ _ _ _).trans hh⟩
  · rintro _ _ ⟨v,w,he,rfl,rfl⟩
    have hh := h.kept (show ((E \ R).map (g.trans (old (Edge R)))).Adj
      (.inl (g v)) (.inl (g w)) from ⟨v,w,he,rfl,rfl⟩)
    refine ⟨⟨hE he.1,he.2⟩,?_⟩
    rw [move,if_pos rfl]
    exact Or.inl hh
  · exact fun e h' ↦ h.avoid e ((hu e r).mp h'.2)
  · exact fun i e e' hc he he' ↦ h.distinct i e e' hc ((hu e i).mp he.2) ((hu e' i).mp he'.2)

theorem exterior_of_list_host (a : ListHostTheorem.{u}) : ExteriorTheorem.{u} := by
  intro θ ρ ht ht' hr hr'
  obtain ⟨ε,he,D,hD⟩ := a θ ρ ht ht' hr hr'
  obtain ⟨K,hK⟩ := full_list_theorem.{u} (θ/5) (by positivity) (by linarith)
  obtain ⟨L,hL⟩ := Sampling.large_eventually ht
  refine ⟨ε,he,max D (max ⌈K⌉₊ L),?_⟩
  intro k hk V fV G E x cl A h
  obtain ⟨hd,hb⟩ := max_le_iff.mp hk
  obtain ⟨hkc,hl⟩ := max_le_iff.mp hb
  obtain ⟨R,W,fW,g,H,F,r,B,M,n,T,t⟩ := hD k hd G E x cl A h
  have ha := hL _ hl
  obtain ⟨S,M',Z,hz⟩ := t.host.reserve h.2.2.1 ht ht' ha
  obtain ⟨P,hP,hp,hc⟩ := t.host.open_preserving hz ht ht' ha.log_bound
    (hK _ (Nat.ceil_le.mp hkc) _ n M' Z)
  obtain ⟨F',r',u⟩ := t.finish h.2.2.2.subset hP hp hc
  exact ⟨R,F',r',u⟩

end LinearArboricity.Cycles.Detach
