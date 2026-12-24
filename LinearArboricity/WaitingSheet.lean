import LinearArboricity.WaitingSeatSplit

/-! Expansion into one copy of each vertex per group. No path
moves between distinct groups. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Transfer Sequence Directions

variable {V J : Type*} [Fintype V] [Fintype J] {L : J → SimpleGraph V}
    {d K k l m : ℕ} {S : Finset (Sym2 V)} {i j : J} {x y : V}

def sheets (L : J → SimpleGraph V) : SimpleGraph (J × V) where
  Adj a b := a.1 = b.1 ∧ (L a.1).Adj a.2 b.2
  symm := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨h,hh⟩
    change i = j at h
    subst j
    exact ⟨rfl,hh.symm⟩
  loopless := fun _ h => h.2.ne rfl

def pin (L : J → SimpleGraph V) (j : J) : L j →g sheets L :=
  ⟨Prod.mk j,fun h => ⟨rfl,h⟩⟩

omit [Fintype V] [Fintype J] in
lemma pin_inj (L : J → SimpleGraph V) (j : J) : Function.Injective (pin L j) :=
  fun _ _ h => congrArg Prod.snd h

omit [Fintype V] [Fintype J] in
lemma same {a b : J × V} (p : (sheets L).Walk a b) : a.1 = b.1 := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact h.1.trans ih

omit [Fintype V] [Fintype J] in
lemma walk_aux {a b : J × V} (p : (sheets L).Walk a b) :
    ∀ j x y (ha : a = (j,x)) (hb : b = (j,y)),
      ∃ q : (L j).Walk x y, q.map (pin L j) = p.copy ha hb := by
  induction p with
  | nil =>
    rintro j x y rfl h
    obtain ⟨_,rfl⟩ := Prod.mk.inj h
    exact ⟨.nil,rfl⟩
  | @cons a b c h p ih =>
    rintro j x y rfl rfl
    rcases b with ⟨i,z⟩
    have hu : j = i := h.1
    subst i
    obtain ⟨q,hq⟩ := ih j z y rfl rfl
    refine ⟨.cons h.2 q,?_⟩
    rw [Walk.map_cons,hq]
    rfl

omit [Fintype V] [Fintype J] in
lemma walk (p : (sheets L).Walk (j,x) (j,y)) :
    ∃ q : (L j).Walk x y, q.map (pin L j) = p :=
  walk_aux p j x y rfl rfl

omit [Fintype V] [Fintype J] in
lemma girth (h : ∀ i, Girth (L i) l) : Girth (sheets L) l := by
  rintro ⟨i,x⟩ p hp
  obtain ⟨q,rfl⟩ := walk p
  rw [Walk.length_map]
  exact h i x q ((Walk.map_isCycle_iff_of_injective (pin_inj _ _)).mp hp)

omit [Fintype V] [Fintype J] in
lemma edge_sheet (L : J → SimpleGraph V) (e : Sym2 (J × V)) (he : e ∈ (sheets L).edgeSet) :
    ∃ i, e.map Prod.snd ∈ (L i).edgeSet ∧ (e.map Prod.snd).map (pin L i) = e := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rcases a with ⟨i,x⟩
    rcases b with ⟨j,y⟩
    have hu : i = j := he.1
    subst j
    exact ⟨i,he.2,rfl⟩

omit [Fintype V] [Fintype J] in
lemma distinct (hd : ∀ i j, ∀ e ∈ (L i).edgeSet, e ∈ (L j).edgeSet → i = j) :
    Set.InjOn (Sym2.map Prod.snd) (sheets L).edgeSet := by
  intro e he f hf h
  obtain ⟨i,hi,hu⟩ := edge_sheet L e he
  obtain ⟨j,hj,hv⟩ := edge_sheet L f hf
  rw [h] at hi hu
  rw [hd _ _ _ hi hj,hv] at hu
  exact hu.symm

lemma degree_le (h : ∀ j v, (L j).degree v ≤ k) (v) : (sheets L).degree v ≤ k := by
  rcases v with ⟨i,x⟩
  refine le_trans ?_ (h i x)
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro y hy
    exact (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hy).2
  · intro y hy z hz h
    exact Prod.ext (((mem_neighborFinset _ _ _).mp hy).1.symm.trans
      ((mem_neighborFinset _ _ _).mp hz).1) h

lemma clean (S : Finset (Sym2 V)) (p : (L j).Walk x y) :
    ((p.map (pin L j)).edges.filter
      (· ∈ eligible (sheets L) (Sym2.map Prod.snd) S)).length =
      (p.edges.filter (· ∈ S)).length := by
  induction p with
  | nil => rfl
  | @cons x z y h p ih =>
    rw [Walk.map_cons,Walk.edges_cons,Walk.edges_cons,List.filter_cons,List.filter_cons]
    have he : s(pin L j x,pin L j z) ∈ eligible (sheets L) (Sym2.map Prod.snd) S ↔
        s(x,z) ∈ S :=
      ⟨fun h => (mem_filter.mp h).2,
        fun hh => mem_filter.mpr ⟨mem_edgeFinset.mpr ((pin L j).map_adj h),hh⟩⟩
    rw [Walk.edges_map] at ih
    by_cases hz : s(x,z) ∈ S <;> simp [he,hz,ih]

lemma windows (h : ∀ j, Windows (L j) S l k) :
    Windows (sheets L) (eligible (sheets L) (Sym2.map Prod.snd) S) l k := by
  rintro ⟨i,x⟩ ⟨j,y⟩ p hp ht
  have he : i = j := same p
  subst j
  obtain ⟨q,rfl⟩ := walk p
  rw [Walk.length_map] at ht
  have hh := h i q hp.of_map ht
  rw [← clean (L := L) S q] at hh
  refine hh.trans (le_of_eq (congrArg (fun f => k * ((q.map (pin L i)).edges.filter f).length) ?_))
  funext e
  simp

end LinearArboricity.Terminal.Project
