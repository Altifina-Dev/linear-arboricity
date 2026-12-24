import LinearArboricity.CoverAttach
import LinearArboricity.Local

/-! Structure of the initial receiver. A vertex of degree two is an attachment
point. Such vertices are nonadjacent, so each component is a path of one or
two edges. The untouched matching has large coverage on all test sets. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cover

universe u

variable {V : Type u} [Fintype V] {d : ℕ} {G M : SimpleGraph V}
  {A : Finset (Finset V)} {Z : Finset V} {T : Finset (V × V)}

def join (M : SimpleGraph V) (T : Finset (V × V)) : SimpleGraph V where
  Adj x y := M.Adj x y ∨ x ≠ y ∧ ((x,y) ∈ T ∨ (y,x) ∈ T)
  symm _ _ h := h.imp SimpleGraph.Adj.symm (fun ha => ⟨ha.1.symm, ha.2.symm⟩)
  loopless _ h := h.elim (fun h => h.ne rfl) (fun h => h.1 rfl)

omit [Fintype V] in
lemma join_insert {a : V × V} (hne : a.1 ≠ a.2) :
    join M (insert a T) = addEdge (join M T) a.1 a.2 := by
  rcases a with ⟨x, y⟩
  ext u v
  simp only [join, mem_insert, Prod.mk.injEq, addEdge_adj]
  grind

lemma join_unchanged {x : V} (hx : ∀ a ∈ T, x ≠ a.1 ∧ x ≠ a.2) :
    (join M T).degree x = M.degree x := by
  apply congrArg card
  ext y
  simp only [SimpleGraph.mem_neighborFinset, join]
  exact ⟨fun h => h.elim id fun hh => hh.2.elim
    (fun h => ((hx _ h).1 rfl).elim) (fun h => ((hx _ h).2 rfl).elim), Or.inl⟩

lemma matching_forest (hm : ∀ x, M.degree x ≤ 1) : IsLinearForest M := by
  refine ⟨?_, fun x => (hm x).trans (by decide)⟩
  intro x p hp
  have h1 := (M.mem_neighborFinset x _).mpr (p.adj_snd hp.not_nil)
  have h2 := (M.mem_neighborFinset x _).mpr (p.adj_penultimate hp.not_nil).symm
  exact hp.snd_ne_penultimate (card_le_one.mp (hm x) _ h1 _ h2)

lemma Attached.disjoint (a : Attached G M Z T) {x y : V × V}
    (hx : x ∈ T) (hy : y ∈ T) (hn : x ≠ y) :
    (x.1 ≠ y.1 ∧ x.1 ≠ y.2) ∧ (x.2 ≠ y.1 ∧ x.2 ≠ y.2) := by
  obtain ⟨hu, _, _, hv⟩ := a.edge x hx
  obtain ⟨hu', _, _, hv'⟩ := a.edge y hy
  exact ⟨⟨fun he => hn ((a.once x.1 hu).unique ⟨hx, rfl⟩ ⟨hy, he.symm⟩),
    fun he => hv' (he ▸ hu)⟩, fun he => hv (he.symm ▸ hu'),
    fun he => a.distinct hx hy hn (congrArg (Cycles.key M) he)⟩

lemma Attached.linear (a : Attached G M Z T) (hm : ∀ x, M.degree x ≤ 1)
    (Q : Finset (V × V)) (hq : Q ⊆ T) : IsLinearForest (join M Q) := by
  induction Q using Finset.induction_on with
  | empty =>
    have he : join M ∅ = M := by ext; simp [join]
    rw [he]
    exact matching_forest hm
  | @insert x Q hn ih =>
    have hx := hq (mem_insert_self _ _)
    have hsub := Subset.trans (subset_insert x Q) hq
    have hh (y) (hy : y ∈ Q) := a.disjoint hx (hsub hy) (fun e => hn (e.symm ▸ hy))
    have hne := (a.edge x hx).2.1.ne
    rw [join_insert hne]
    refine (ih hsub).addEdge hne ?_ ?_
    · rw [join_unchanged (fun y hy => (hh y hy).1)]
      exact Nat.eq_zero_of_not_pos fun h => mem_missed.mp (a.edge x hx).1
        ((M.degree_pos_iff_mem_support _).mp h)
    · rw [join_unchanged (fun y hy => (hh y hy).2)]
      exact hm _

lemma Attached.high (a : Attached G M Z T) (hm : ∀ x, M.degree x ≤ 1) {x : V}
    (hx : 1 < (join M T).degree x) : ∃ t ∈ T, t.2 = x := by
  by_contra! hn
  by_cases hu : x ∈ missed M
  · obtain ⟨t, ⟨ht, ht'⟩, huniq⟩ := a.once x hu
    have hsub : (join M T).neighborFinset x ⊆ {t.2} := by
      intro y hy
      rcases ((join M T).mem_neighborFinset x y).mp hy with h | ⟨_, h | h⟩
      · exact (mem_missed.mp hu ⟨y, h⟩).elim
      · exact mem_singleton.mpr (congrArg Prod.snd (huniq _ ⟨h, rfl⟩))
      · exact (hn _ h rfl).elim
    exact hx.not_ge ((card_le_card hsub).trans (card_singleton _).le)
  · have he : (join M T).degree x = M.degree x :=
      join_unchanged fun t ht => ⟨fun e => hu (e.symm ▸ (a.edge t ht).1), (hn _ ht).symm⟩
    exact hx.not_ge (he.le.trans (hm x))

lemma Attached.no_adj_high (a : Attached G M Z T) (hm : ∀ x, M.degree x ≤ 1)
    {x y : V} (he : (join M T).Adj x y) :
    (join M T).degree x ≤ 1 ∨ (join M T).degree y ≤ 1 := by
  by_contra! hn
  obtain ⟨s, hs, rfl⟩ := a.high hm hn.1
  obtain ⟨t, ht, rfl⟩ := a.high hm hn.2
  rcases he with h | ⟨_, h | h⟩
  · exact a.distinct hs ht (fun e => h.ne (congrArg Prod.snd e)) (Cycles.key_agree hm h)
  · exact (a.edge s hs).2.2.2 (a.edge _ h).1
  · exact (a.edge t ht).2.2.2 (a.edge _ h).1

lemma Attached.sub (a : Attached G M Z T) (hm : M ≤ G) : join M T ≤ G := by
  rintro x y (h | ⟨_, h | h⟩)
  · exact hm h
  · exact (a.edge _ h).2.1
  · exact (a.edge _ h).2.1.symm

lemma Attached.spanning (a : Attached G M Z T) (x : V) : 1 ≤ (join M T).degree x := by
  apply ((join M T).degree_pos_iff_mem_support _).mpr
  by_cases h : x ∈ missed M
  · obtain ⟨⟨u,v⟩, ⟨ht, he⟩, _⟩ := a.once x h
    change u = x at he
    subst u
    exact ⟨v, Or.inr ⟨(a.edge _ ht).2.1.ne, Or.inl ht⟩⟩
  · obtain ⟨y, hy⟩ := not_not.mp (mt mem_missed.mpr h)
    exact ⟨y, Or.inl hy⟩

end LinearArboricity.Cover
