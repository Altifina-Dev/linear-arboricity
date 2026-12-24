import LinearArboricity.CutTransferRankControl

/-! Simultaneous rank choices satisfying both types of test. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Nibble Sampling LocalLemma Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {V I : Type u} [Fintype V] [Fintype I] {n r : ℕ} {M : SimpleGraph V}
    {A T : Fin n → SimpleGraph V} {w : Link V n → ℝ} {C : I → Finset (Point V n)}
    {m : I → ℝ} {h μ : ℝ}

lemma Scale.estimate (s : Scale h μ r) {a b : ℝ} (ha : μ ≤ a) (hb : b ≤ 10*a) :
    h^2 + (1/h^20)^2 * (b*4^2) ≤ 1/h^20 * (a/h^18) := by
  have hp := s.pos
  have he := ((pow_le_pow_right₀ s.one (by decide : 42 ≤ 50)).trans s.lower).trans ha
  have hf : 161 ≤ h^2 := by nlinarith only [s.large]
  field_simp
  linarith only [he,hb,mul_le_mul_of_nonneg_right hf (s.mpos.le.trans ha)]

theorem Data.ranks (a : Data M A w C m h μ) (t : Sparse A T C h μ) (s : Scale h μ r) :
    ∃ z : Draw V r, Success M T h μ z ∧ ∀ i, ((removed M (C i) z).card : ℝ) ≤ m i/h := by
  have hr : 0 < r := by exact_mod_cast s.rpos
  have hp := s.pos
  let v : State r := (⟨0,hr⟩,false)
  have hw (b : State r) : 0 ≤ mass r b := by unfold mass; positivity
  have hq := trivial_baseline (mass r) v hw (mass_sum hr)
  have ht : 0 ≤ 1 / h^20 ∧ 1 / h^20 * 4 ≤ 1 := by
    have hu : h ≤ h^20 := le_self_pow₀ s.one (by decide)
    rw [div_mul_eq_mul_div,div_le_one (by positivity)]
    exact ⟨by positivity,by linarith only [hu,s.large]⟩
  have he (i : Test V I n r) : μ ≤ budget μ m i := by
    cases i
    · exact le_rfl
    · exact a.scale _
  have hu (i : Test V I n r) : h^2 + (1/h^20)^2 *
      ((∑ _j ∈ basis M T C i, (1:ℝ)) * 4^2) ≤ 1/h^20 * (budget μ m i/h^18) := by
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact s.estimate (he i) (a.rows t s i).1
  have hread (i : Test V I n r) : Reads (value M T C i) (basis M T C i) := by
    cases i
    · exact count_reads M T _
    · exact extreme_reads M _
  have hchange (i : Test V I n r) : Changes (value M T C i) (basis M T C i) (fun _ ↦ 4) := by
    cases i
    · exact Ranks.count_changes M T (fun j x ↦
        (degree_le_of_le (t.subset j)).trans (a.pair j x)) _
    · exact extreme_changes M _
  obtain ⟨z,hz⟩ := concentrate (p := fun _ ↦ mass r) (a := fun _ ↦ v) (q := fun _ ↦ 1)
    (fun _ ↦ hw) (fun _ ↦ mass_sum hr) (fun _ ↦ hq) s.room
    (value M T C) (basis M T C) (fun _ ↦ 4) (fun _ ↦ 1 / h^20)
    (fun i ↦ budget μ m i/h^18) hread hchange (fun i ↦ (a.rows t s i).2) (a.columns t s)
    (fun _ ↦ ht) hu
  refine ⟨z,fun i ↦ hz (.inl i),fun i ↦ ?_⟩
  rw [removed_card]
  have hc : extremes M (C i) z - mean (weight (fun _ : Sym2 V ↦ mass r))
      (extremes M (C i)) ≤ m i/h^18 := (abs_le.mp (hz (.inr i))).2
  rw [extreme_mean _ _ hr] at hc
  have hm := s.mpos.trans_le (a.scale i)
  have hl := (Nat.cast_le (α := ℝ)).mpr (ends_card (C i)) |>.trans (a.controls i)
  have he' : (21:ℝ)*h ≤ h^11 := by
    have hh := pow_le_pow_right₀ s.one (by decide : 2 ≤ 11)
    linarith only [hh,mul_le_mul_of_nonneg_right s.large hp.le,hp]
  have hu' : m i / h^18 ≤ m i / (21*h) := div_le_div_of_nonneg_left hm.le (by positivity)
    (he'.trans (pow_le_pow_right₀ s.one (by decide)))
  have ht' : 1/(r:ℝ) ≤ 1/(21*h) := one_div_le_one_div_of_le (by positivity) (he'.trans s.ranks)
  have hb := mul_le_mul hl ht' (by positivity) (by positivity)
  have hk : 10*m i*(1/(21*h)) + m i/(21*h) ≤ m i/h := by field_simp; linarith only [hm]
  linarith only [hc,hb,hu',hk]

end LinearArboricity.Cycles.StageRanks

/-!
For every remaining path end one of the tested neighbor states is
available and only neighbors in that state survive.
-/

namespace LinearArboricity.Cycles.StageRanks

open Nibble Sampling LocalLemma Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {V I : Type u} [Fintype V] [Fintype I] {n r : ℕ} {M : SimpleGraph V}
    {A T : Fin n → SimpleGraph V} {w : Link V n → ℝ} {C : I → Finset (Point V n)}
    {m : I → ℝ} {h μ : ℝ} {z : Draw V r}

def ranked (M : SimpleGraph V) (T : Fin n → SimpleGraph V) (z : Draw V r)
    (j : Fin n) := restrict M z (T j)

noncomputable def kept (M : SimpleGraph V) (C : I → Finset (Point V n)) (z : Draw V r) (i : I) :=
  C i \ removed M (C i) z

omit [Fintype I] in
lemma alive {i : I} {x : V} (hx : Sum.inr x ∈ kept M C z i) :
    ∃ b, Next (state M z x) b := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
  by_contra h
  exact h₂ (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h₁⟩,h⟩,rfl⟩)

omit [Fintype I] in
lemma around_eq (M : SimpleGraph V) (T : Fin n → SimpleGraph V) (z : Draw V r)
    (x : V) {b : State r} (hb : Next (state M z x) b) :
    ((around (ranked M T z) x).card : ℝ) = Ranks.count M T (.inr (x,b)) z := by
  letI : DecidableEq (State r) := fun _ _ ↦ Classical.propDecidable _
  have he : around (ranked M T z) x =
      (around T x).filter (fun y ↦ state M z y = b) := by
    ext y
    constructor
    · intro hy
      obtain ⟨j,hj⟩ := around_mem.mp hy
      exact mem_filter.mpr ⟨around_mem.mpr ⟨j,hj.1⟩,next_unique hj.2 hb⟩
    · intro hy
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
      obtain ⟨j,hj⟩ := around_mem.mp h₁
      exact around_mem.mpr ⟨j,hj,by rwa [h₂]⟩
  rw [he]
  rfl

lemma Data.separated (a : Data M A w C m h μ) (t : Sparse A T C h μ) :
    Pairwise fun i j ↦ Disjoint (T i).edgeSet (T j).edgeSet :=
  fun i j hij ↦ (a.separate hij).mono (edgeSet_mono (t.subset i)) (edgeSet_mono (t.subset j))

lemma Data.restricted (a : Data M A w C m h μ) (t : Sparse A T C h μ) (z : Draw V r) :
    Pairwise fun i j ↦ Disjoint (ranked M T z i).edgeSet (ranked M T z j).edgeSet :=
  fun _ _ hij ↦ (a.separated t hij).mono (edgeSet_mono (restrict_le _ _ _))
    (edgeSet_mono (restrict_le _ _ _))

lemma Data.upper_rank (a : Data M A w C m h μ) (t : Sparse A T C h μ)
    (s : Scale h μ r) (g : Success M T h μ z) (x : Point V n) :
    (deg vertices (triples (ranked M T z)) x : ℝ) ≤
      (1+1/(2*h)^6) * (μ/(2*r)) := by
  have hr : 0 < r := by exact_mod_cast s.rpos
  have hu := t.upper x
  cases x with
  | inl j =>
    have hg := g (.inl j)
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
    rw [path_degree,← around_count (a.separated t)] at hu
    rw [path_degree,← around_count (a.restricted t z)]
    rcases (around (ranked M T z) x).eq_empty_or_nonempty with he | ⟨y,hy⟩
    · rw [he,card_empty,Nat.cast_zero]
      have hp := s.pos
      have hm := s.mpos
      positivity
    obtain ⟨j,hj⟩ := around_mem.mp hy
    have hg := g (.inr (x,state M z y))
    rw [end_mean M hr] at hg
    rw [around_eq M T z x hj.2]
    exact s.high hu (by linarith only [(abs_le.mp hg).2])

lemma Data.lower_rank (a : Data M A w C m h μ) (t : Sparse A T C h μ)
    (s : Scale h μ r) (g : Success M T h μ z) (i : I) (x : Point V n)
    (hx : x ∈ kept M C z i) :
    (1-1/(2*h)^6) * (μ/(2*r)) ≤ (deg vertices (triples (ranked M T z)) x : ℝ) := by
  have hr : 0 < r := by exact_mod_cast s.rpos
  have hu := t.lower i x (mem_sdiff.mp hx).1
  cases x with
  | inl j =>
    have hg := g (.inl j)
    rw [label_mean a.matching hr T (fun j x y h ↦ a.ends j x y (t.subset j h))] at hg
    rw [label_degree] at hu ⊢
    rw [ranked,restrict_count]
    refine s.low hu ?_
    change _ ≤ Ranks.count M T (.inl j) z
    linarith only [(abs_le.mp hg).1]
  | inr x =>
    rw [path_degree,← around_count (a.separated t)] at hu
    rw [path_degree,← around_count (a.restricted t z)]
    obtain ⟨b,hb⟩ := alive hx
    have hg := g (.inr (x,b))
    rw [end_mean M hr] at hg
    rw [around_eq M T z x hb]
    have ha : (1 - 1 / (r : ℝ)) / (2*r) ≤ 1 / (2 * r) :=
      div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
    have hc := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) (around T x).card)
    exact s.low hu (by linarith only [hc,(abs_le.mp hg).1])

end LinearArboricity.Cycles.StageRanks
