import LinearArboricity.CutTransferRankTests

/-!
Weighted triples in the stage application of §6.2. The labels need no
matching lower degree unless controlled. All control sets may contain
both path ends and labels.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Nibble Sampling LocalLemma Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {V I : Type u} [Fintype V] [Fintype I] {n r : ℕ} {M : SimpleGraph V}
    {A T : Fin n → SimpleGraph V} {w : Link V n → ℝ} {C : I → Finset (Point V n)}
    {m : I → ℝ} {h μ : ℝ} {z : Draw V r} {P : Finset (Link V n)}

lemma Data.setup (a : Data M A w C m h μ) (t : Sparse A T C h μ) (s : Scale h μ r)
    (z : Draw V r) :
    Setup vertices (triples (ranked M T z)) (kept M C z) m (2*h) (μ/(2*r)) := by
  have he : exp h ≤ exp (2*h) := exp_le_exp.mpr (by linarith only [s.pos])
  have hj j : ranked M T z j ≤ A j := (restrict_le _ _ _).trans (t.subset j)
  have hc i : kept M C z i ⊆ C i := sdiff_subset
  have hn i : ((kept M C z i).card : ℝ) ≤ (C i).card := Nat.cast_le.mpr (card_le_card (hc i))
  refine ⟨fun _ ↦ triple_card _,pair_bound (a.restricted t z) (fun j x ↦
    (degree_le_of_le (hj j)).trans (a.pair j x)),?_,fun i ↦
    (hn i).trans ((a.size i).trans he),fun i ↦ (hn i).trans (a.controls i),
    fun i _ ↦ s.controls.trans (a.scale i)⟩
  intro x
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) ((a.occurs x).trans he)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,hc i (mem_filter.mp hi).2⟩

noncomputable def links (P : Finset (Link V n)) : SimpleGraph V :=
  fromEdgeSet (Prod.snd '' (P : Set (Link V n)))

lemma links_mem (hp : P ⊆ triples T) (e : Sym2 V) :
    e ∈ (links P).edgeSet ↔ ∃ j, (j,e) ∈ P := by
  unfold links
  rw [edgeSet_fromEdgeSet]
  constructor
  · rintro ⟨⟨⟨j,f⟩,hj,h⟩,_⟩
    change f = e at h
    exact ⟨j,h ▸ hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨⟨(j,e),hj,rfl⟩,(T j).not_isDiag_of_mem_edgeSet (mem_triples.mp (hp hj))⟩

lemma links_degree (hp : P ⊆ triples T) (hm : Matched vertices P) (x : V) :
    (links P).degree x ≤ 1 := by
  rw [← card_neighborFinset_eq_degree]
  apply card_le_one_iff.mpr
  intro y z hy hz
  obtain ⟨i,hi⟩ := (links_mem hp s(x,y)).mp ((links P).mem_neighborFinset _ _ |>.mp hy)
  obtain ⟨j,hj⟩ := (links_mem hp s(x,z)).mp ((links P).mem_neighborFinset _ _ |>.mp hz)
  have he : (i,s(x,y)) = (j,s(x,z)) := by
    by_contra hn
    exact disjoint_left.mp (hm _ hi _ hj hn) (path_mem.mpr (Sym2.mem_mk_left _ _))
      (path_mem.mpr (Sym2.mem_mk_left _ _))
  rcases Sym2.eq_iff.mp (congrArg Prod.snd he) with h | h
  · exact h.2
  · exact h.2.trans h.1

structure Output (M : SimpleGraph V) (A : Fin n → SimpleGraph V)
    (C : I → Finset (Point V n)) (m : I → ℝ) (h : ℝ) (P : Finset (Link V n)) : Prop where
  subset : P ⊆ triples A
  matching : Matched vertices P
  linear : IsLinearForest (M ⊔ links P)
  missed : ∀ i, ((C i \ P.biUnion vertices).card : ℝ) ≤ 2*m i/h

theorem Data.finish (a : Data M A w C m h μ) (t : Sparse A T C h μ)
    (hc : ∀ i, ((removed M (C i) z).card : ℝ) ≤ m i/h)
    (hp : P ⊆ triples (ranked M T z)) (hm : Matched vertices P)
    (he : ∀ i, ((kept M C z i \ P.biUnion vertices).card : ℝ) ≤ 2*m i/(2*h)) :
    Output M A C m h P := by
  have hr : Ranked M (ranked M T z) (fun x ↦ ht (state M z x)) :=
    ⟨fun _ _ hxy ↦ fixed_ascends a.matching z hxy,fun _ _ _ hxy ↦ hxy.2⟩
  refine ⟨?_,hm,hr.linear a.matching (links_degree hp hm) ?_,fun i ↦ ?_⟩
  · intro e h
    exact mem_triples.mpr (edgeSet_mono ((restrict_le M z (T e.1)).trans
      (t.subset _)) (mem_triples.mp (hp h)))
  · intro x y h
    obtain ⟨j,hj⟩ := (links_mem hp s(x,y)).mp h
    exact ⟨j,mem_triples.mp (hp hj)⟩
  · have hs : C i \ P.biUnion vertices ⊆
        (kept M C z i \ P.biUnion vertices) ∪ removed M (C i) z := by
      intro x hx
      by_cases hh : x ∈ removed M (C i) z
      · exact mem_union_right _ hh
      obtain ⟨hl,hu⟩ := mem_sdiff.mp hx
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hl,hh⟩,hu⟩)
    have hh := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hs).trans (card_union_le _ _))
    rw [Nat.cast_add] at hh
    exact hh.trans ((add_le_add (he i) (hc i)).trans_eq (by ring))

theorem matching :
    ∃ H : ℝ, ∀ h μ : ℝ, H ≤ h → h^50 ≤ μ → μ ≤ exp h →
      ∀ (V : Type u) [Fintype V] (n : ℕ) (M : SimpleGraph V)
        (A : Fin n → SimpleGraph V) (w : Link V n → ℝ)
        (I : Type u) [Fintype I] (C : I → Finset (Point V n)) (m : I → ℝ),
        Data M A w C m h μ → ∃ P, Output M A C m h P := by
  obtain ⟨K,run⟩ := matching_of_one_round (one_round.{u})
  refine ⟨max K 2000000,?_⟩
  intro h μ hh hm he V fV n M A w I fI C m a
  obtain ⟨hK,h₁⟩ := max_le_iff.mp hh
  obtain ⟨r,s⟩ := scale_exists h₁ hm he
  obtain ⟨T,t⟩ := a.thin s.room hm
  obtain ⟨z,g,hc⟩ := a.ranks t s
  have hd : μ/(2*r) ≤ exp (2*h) := by
    have hr : 1 ≤ (r:ℝ) := (one_le_pow₀ s.one).trans s.ranks
    exact (div_le_self s.mpos.le (by linarith only [hr])).trans
      (he.trans (exp_le_exp.mpr (by linarith only [s.pos])))
  obtain ⟨P,hp,hq,hl⟩ := run (2*h) (μ/(2*r)) (by linarith only [hK,h₁]) s.initial hd
    _ _ _ _ _ _ _ (a.setup t s z) ⟨a.upper_rank t s g,a.lower_rank t s g⟩
  exact ⟨P,a.finish t hc hp hq hl⟩

end LinearArboricity.Cycles.StageRanks
