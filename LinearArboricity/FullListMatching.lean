import LinearArboricity.FullListRankTests

/-! Applying the rank tests with codegree two, with no restriction on
repeated end pairs other than the stated codegree bound. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Nibble Sampling LocalLemma Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {V I : Type u} [Fintype V] [Fintype I] {n r : ℕ} {M : SimpleGraph V}
    {A T : Fin n → SimpleGraph V} {w : Link V n → ℝ} {C : I → Finset (Point V n)}
    {m : I → ℝ} {h μ : ℝ} {z : Draw V r}

variable {P : Finset (Link V n)}

structure Paired (M : SimpleGraph V) (A : Fin n → SimpleGraph V) : Prop where
  matching : ∀ x, M.degree x ≤ 1
  ends : ∀ j x y, (A j).Adj x y → x ∈ M.support ∧ y ∈ M.support ∧ ¬M.Adj x y

omit [Fintype I] in
lemma Paired.upper_rank (a : Paired M A) (t : Sparse A T C h μ)
    (s : Scale h μ r) (g : Good M T h μ z) (x : Point V n) :
    (deg vertices (triples (ranked M T z)) x : ℝ) ≤
      (1+1/(2*h)^6) * (μ/(2*r)) := by
  have hr : 0 < r := by exact_mod_cast s.rpos
  have hu := t.upper x
  cases x with
  | inl j =>
    have hg := g (.inl j)
    simp only [tally] at hg
    rw [label_mean a.matching hr T (fun j x y h ↦ a.ends j x y (t.subset j h))] at hg
    rw [label_degree] at hu ⊢
    rw [ranked,restrict_count]
    have hb : (1 - 1 / (r : ℝ)) / (2*r) ≤ 1 / (2 * r) :=
      div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
    have hc := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (T j).edgeFinset.card)
    refine s.high hu ?_
    change Ranks.count M T (.inl j) z ≤ _
    linarith only [hc,(abs_le.mp hg).2]
  | inr x =>
    rw [path_degree,← near_card] at hu
    rw [path_degree,← near_card]
    rcases (near (ranked M T z) x).eq_empty_or_nonempty with he | ⟨y,hy⟩
    · rw [he,card_empty,Nat.cast_zero]
      have hp := s.pos
      have hm := s.mpos
      positivity
    have hj := (mem_filter.mp hy).2
    have hg := g (.inr (x,state M z y.2))
    rw [tally_mean M hr] at hg
    rw [near_eq M T z x hj.2]
    exact s.high hu (by linarith only [(abs_le.mp hg).2])

omit [Fintype I] in
lemma Paired.lower_rank (a : Paired M A) (t : Sparse A T C h μ)
    (s : Scale h μ r) (g : Good M T h μ z) (i : I) (x : Point V n)
    (hx : x ∈ kept M C z i) :
    (1-1/(2*h)^6) * (μ/(2*r)) ≤ (deg vertices (triples (ranked M T z)) x : ℝ) := by
  have hr : 0 < r := by exact_mod_cast s.rpos
  have hu := t.lower i x (mem_sdiff.mp hx).1
  cases x with
  | inl j =>
    have hg := g (.inl j)
    simp only [tally] at hg
    rw [label_mean a.matching hr T (fun j x y h ↦ a.ends j x y (t.subset j h))] at hg
    rw [label_degree] at hu ⊢
    rw [ranked,restrict_count]
    refine s.low hu ?_
    change _ ≤ Ranks.count M T (.inl j) z
    linarith only [(abs_le.mp hg).1]
  | inr x =>
    rw [path_degree,← near_card] at hu
    rw [path_degree,← near_card]
    obtain ⟨b,hb⟩ := alive hx
    have hg := g (.inr (x,b))
    rw [tally_mean M hr] at hg
    rw [near_eq M T z x hb]
    have ha : (1 - 1 / (r : ℝ)) / (2*r) ≤ 1 / (2 * r) :=
      div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
    have hc := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) (near T x).card)
    exact s.low hu (by linarith only [hc,(abs_le.mp hg).1])

lemma Weighted.setup (a : Weighted A w C m h μ) (t : Sparse A T C h μ) (s : Scale h μ r)
    (z : Draw V r) :
    Setup vertices (triples (ranked M T z)) (kept M C z) m (2*h) (μ/(2*r)) := by
  have he : exp h ≤ exp (2*h) := exp_le_exp.mpr (by linarith only [s.pos])
  have hj j : ranked M T z j ≤ A j := (restrict_le _ _ _).trans (t.subset j)
  have hc i : kept M C z i ⊆ C i := sdiff_subset
  have hn i : ((kept M C z i).card : ℝ) ≤ (C i).card := Nat.cast_le.mpr (card_le_card (hc i))
  refine ⟨fun _ ↦ triple_card _,a.pairs hj,?_,fun i ↦
    (hn i).trans ((a.size i).trans he),fun i ↦ (hn i).trans (a.controls i),
    fun i _ ↦ s.controls.trans (a.scale i)⟩
  intro x
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) ((a.occurs x).trans he)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,hc i (mem_filter.mp hi).2⟩

omit [Fintype I] in
theorem Paired.finish (a : Paired M A) (t : Sparse A T C h μ)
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

theorem full_matching :
    ∃ H : ℝ, ∀ h μ : ℝ, H ≤ h → h^50 ≤ μ → μ ≤ exp h →
      ∀ (V : Type u) [Fintype V] (n : ℕ) (M : SimpleGraph V)
        (A : Fin n → SimpleGraph V) (w : Link V n → ℝ)
        (I : Type u) [Fintype I] (C : I → Finset (Point V n)) (m : I → ℝ),
        Paired M A → Weighted A w C m h μ → ∃ P, Output M A C m h P := by
  obtain ⟨K,run⟩ := matching_of_one_round (one_round.{u})
  refine ⟨max K 2000000,?_⟩
  intro h μ hh hm he V fV n M A w I fI C m u a
  obtain ⟨hK,h₁⟩ := max_le_iff.mp hh
  obtain ⟨r,s⟩ := scale_exists h₁ hm he
  obtain ⟨T,t⟩ := a.thin s.room hm
  obtain ⟨z,g,hc⟩ := a.ranks (M := M) t s
  have hd : μ/(2*r) ≤ exp (2*h) := by
    have hr : 1 ≤ (r:ℝ) := (one_le_pow₀ s.one).trans s.ranks
    exact (div_le_self s.mpos.le (by linarith only [hr])).trans
      (he.trans (exp_le_exp.mpr (by linarith only [s.pos])))
  obtain ⟨P,hp,hq,hl⟩ := run (2*h) (μ/(2*r)) (by linarith only [hK,h₁]) s.initial hd
    _ _ _ _ _ _ _ (a.setup (M := M) t s z) ⟨u.upper_rank t s g,u.lower_rank t s g⟩
  exact ⟨P,u.finish t hc hp hq hl⟩

end LinearArboricity.Cycles.StageRanks
