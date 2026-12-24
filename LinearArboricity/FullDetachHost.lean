import LinearArboricity.FullDetachCycles
import LinearArboricity.FullDetachMap

/-! Transfer an indexed cycle-list host on old vertices to the full
graph with leaves. Only the loads at old vertices can be nonzero. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.Detach

universe u

variable {V U W : Type u} {G H : SimpleGraph V} {f : U → V} {Q : U → Prop}

variable [Fintype V] [Fintype W] [Fintype U]
  {q n d : ℕ} {θ : ℝ} {M B : SimpleGraph W} {F : Fin q → SimpleGraph W}
  {T : Fin n → SimpleGraph W} {r : Fin q} {A : Finset (Finset V)}

noncomputable local instance (priority := 2500) hostDec (L : SimpleGraph W) :
    DecidableRel L.Adj := fun _ _ ↦ Classical.propDecidable _

omit [Fintype V] in
lemma mapped_budget (h : Budget T d θ) (ht : θ < 1 / 10) :
    Budget (fun j ↦ (T j).map (old U)) d θ := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j hij
    rw [edgeSet_map,edgeSet_map]
    refine Set.disjoint_left.mpr ?_
    rintro e ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
    exact Set.disjoint_left.mp (h.separate hij) ha ((old U).sym2Map.injective he ▸ hb)
  · intro j
    rw [mapped_edges,card_map]
    exact h.lower j
  · intro j
    rw [mapped_edges,card_map]
    exact h.upper j
  · rintro j (v|e)
    · rw [mapped_old]
      exact h.atMostTwo j v
    · rw [mapped_fresh]
      decide
  · rintro (v|e)
    · refine le_trans (le_of_eq ?_) (h.budget v)
      refine sum_congr rfl fun j _ ↦ ?_
      rw [mapped_old,mapped_edges,card_map]
    · simp only [load,mapped_fresh,Nat.cast_zero,zero_div,sum_const_zero]
      linarith

omit [Fintype V] [Fintype U] [Fintype W] in
lemma map_split (B M : SimpleGraph W) :
    (B ⊔ M).map (old U) = B.map (old U) ⊔ M.map (old U) := by
  refine le_antisymm ?_ (sup_le (map_monotone _ le_sup_left) (map_monotone _ le_sup_right))
  rintro _ _ ⟨x,y,h,rfl,rfl⟩
  rcases (sup_adj _ _ _ _).mp h with hb|hm
  · exact Or.inl ⟨x,y,hb,rfl,rfl⟩
  · exact Or.inr ⟨x,y,hm,rfl,rfl⟩

omit [Fintype V] [Fintype U] [Fintype W] in
lemma map_separate (hs : Disjoint B.support M.support) :
    Disjoint (B.map (old U)).support (M.map (old U)).support := by
  refine Set.disjoint_left.mpr ?_
  rintro (v|e) h h'
  · exact Set.disjoint_left.mp hs ((old_support _ _).mp h) ((old_support _ _).mp h')
  · exact fresh_support _ _ h

variable {J : SimpleGraph W} {g : V ↪ W}

omit [Fintype V] [Fintype W] [Fintype U] in
lemma coloring_add
    (hs : ∀ i, F i ≤ J) (hu : ∀ x y, J.Adj x y → ∃! i, (F i).Adj x y)
    (a : U → W) (p : U → Fin q) :
    (∀ i, augment (F i) a (fun e ↦ p e = i) ≤ augment J a (fun _ ↦ True)) ∧
    ∀ x y, (augment J a (fun _ ↦ True)).Adj x y →
      ∃! i, (augment (F i) a (fun e ↦ p e = i)).Adj x y := by
  constructor
  · rintro i (x|e) (y|f) h
    · exact hs i h
    · exact ⟨h.1,trivial⟩
    · exact ⟨h.1,trivial⟩
    · exact h
  · rintro (x|e) (y|f) h
    · exact hu x y h
    · exact ⟨p f,⟨h.1,rfl⟩,fun i hi ↦ hi.2.symm⟩
    · exact ⟨p e,⟨h.1,rfl⟩,fun i hi ↦ hi.2.symm⟩
    · exact (fresh_adj h).elim

omit [Fintype V] [Fintype W] [Fintype U] in
lemma filter_same (S : Finset U) (p : U → Prop) {a b : DecidablePred p} :
    @Finset.filter U p a S ⊆ @Finset.filter U p b S := by
  rw [Subsingleton.elim a b]

omit [Fintype V] in
theorem augment_host (h : Host G A d θ g J F r B M T) (ht : θ < 1 / 10)
    (a : U → W) (p : U → Fin q) (hav : ∀ e, p e ≠ r)
    (hr : ∀ i v, (F i).degree v + (univ.filter fun e ↦ a e = v ∧ p e = i).card ≤ 2) :
    Host G A d θ (g.trans (old U)) (augment J a (fun _ ↦ True))
      (fun i ↦ augment (F i) a (fun e ↦ p e = i)) r (B.map (old U)) (M.map (old U))
      (fun j ↦ (T j).map (old U)) := by
  obtain ⟨s,u⟩ := coloring_add h.sub h.unique a p
  have hd i (v : W ⊕ U) : (augment (F i) a (fun e ↦ p e = i)).degree v ≤ 2 := by
    cases v with
    | inl v =>
      rw [old_degree]
      refine le_trans (Nat.add_le_add_left (card_le_card ?_) _) (hr i v)
      exact filter_same _ _
    | inr e =>
      rw [fresh_degree]
      split <;> decide
  refine ⟨fun _ _ he ↦ h.copy he,s,u,⟨augment_acyclic h.receiver.1,hd r⟩,?_,
    map_separate h.separate,?_,?_,fun i _ ↦ hd i,mapped_budget h.lists ht,
    fun j ↦ keep_le (h.inside j),?_,?_⟩
  · rw [no_new hav,h.decompose,map_split]
  · rintro (x|e)
    · rw [mapped_old]
      exact h.matching x
    · rw [mapped_fresh]
      decide
  · intro X hX
    have hh : X.filter (fun x ↦ g.trans (old U) x ∈ (M.map (old U)).support) =
        X.filter fun x ↦ g x ∈ M.support := filter_congr fun x _ ↦ old_support M (g x)
    rw [hh]
    exact h.coverage X hX
  · rintro j _ _ ⟨x,y,hxy,rfl,rfl⟩
    obtain ⟨hx,hy,hn⟩ := h.ends j x y hxy
    exact ⟨(old_support _ _).mpr hx,(old_support _ _).mpr hy,fun he ↦
      hn (map_adj_apply.mp he)⟩
  · intro i hi x z hz
    obtain ⟨y,z',hz',he⟩ := project_cycle hz
    obtain ⟨j,hj⟩ := h.covers i hi y z' hz'
    refine ⟨j,fun e he' ↦ ?_⟩
    change e ∈ z.edgeSet
    rw [he]
    rw [edgeSet_map] at he'
    exact Set.image_mono (show (T j).edgeSet ⊆ z'.edgeSet from hj) he'

end LinearArboricity.Cycles.Detach
