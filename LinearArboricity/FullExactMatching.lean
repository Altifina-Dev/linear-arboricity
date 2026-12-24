import LinearArboricity.FullExactInitial

/-! Selection with the stricter exclusions in §11.2.1. The very
same outcome witnesses the weighted degree tests, the matching,
the port tests and any additional permitted local events. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Sampling LocalLemma Cut Cut.Draw Body LinearArboricity.Scale Payment Nibble Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {k : ℕ} {V : Type u} [Fintype V] {I Y : Type u} [Fintype Y]
    {M : SimpleGraph V} {R : I → Fin k → Y → Finset V}
    {T : I → Payment.Task Y k} {i : I} {u v : Y} {c : Fin k} {x : V}
    {d n : ℕ} {q t : ℝ} {a : Fin n → I} {l r : Fin n → Y}

variable {Q : I → SimpleGraph Y}

theorem simultaneous_scores :
    ∃ H : ℝ, ∀ h μ p K R b : ℝ, H ≤ h → h^50 ≤ μ → μ ≤ exp h → 0 ≤ p → p ≤ 1 →
      0 < K → 2*K ≤ R → fee h μ K < 1 → 0 ≤ b → R*(3*K*fee h μ K+b) ≤ 1/2 →
      ∀ (V : Type u) [Fintype V] (n : ℕ) (M : SimpleGraph V)
        (A : Fin n → SimpleGraph V) (w : Link V n → ℝ)
        (I : Type u) [Fintype I] (C : I → Finset (Point V n)) (m : I → ℝ)
        (J : Type u) [Fintype J] (T : J → Cut.Draw.Task V),
        Initial M A w C m h μ p → (∀ y, ((star A y).card : ℝ) ≤ K) → Checked T p R b →
          ∃ x P, (∀ j, (T j).good x) ∧ Scores A w h μ p x ∧
            Output M (retain A x) (activeControls C x) m h P := by
  obtain ⟨H,run⟩ := matching_after_marks.{u}
  refine ⟨H,?_⟩
  intro h μ p K R b hh hm he hp hp' hk hR hf hb hl V fV n M A w I fI C m J fJ T a hs ht
  have hd := a.demand hp hp' ((by positivity : 0 ≤ h^50).trans hm) hk hs hf
  have ht' := (hd.weaken hR le_rfl).join ht
  have hn : 0 ≤ 3*K*fee h μ K+b := by unfold fee; positivity
  obtain ⟨x,hx⟩ := ht'.choose hp hp' hn hl
  obtain ⟨P,hP⟩ := run h μ p hh hm he V n M _ _ I _ _ x a (fun y ↦ hx (.inl y))
  exact ⟨x,P,fun j ↦ hx (.inr j),fun y ↦ hx (.inl y),hP⟩

structure FilteredMatching (T : I → Payment.Task Y k) (M : SimpleGraph V)
    (R : I → Fin k → Y → Finset V) (d : ℕ) (q t : ℝ) (Q : I → SimpleGraph Y)
    (a : Fin n → I) (l r : Fin n → Y) (f : V → Bool) (P : Finset (Link V n)) : Prop
    extends Lists Q a l r, MarkedInputs T R d t f,
      Output M (retain (candidate M R a l r) f) (activeControls (controls T R a l r) f)
        (sizes T q) (height d) P where
  scores : Scores (candidate M R a l r) (feeAt T d a l r) (height d) (meanDegree d k) (tau d) f
  missed_labels : ∀ i (u : ↥(verts (T i).J)),
    (((activeControls (controls T R a l r) f ⟨i,.inl u⟩) \ P.biUnion vertices).card : ℝ) ≤
      2*q/height d

theorem filtered_stage_matching :
    ∃ H : ℝ, ∀ (d k : ℕ) (q t : ℝ), Growth 60000000 d → H ≤ height d → StageSize d k q →
      ∀ (I V Y : Type u) [Fintype I] [Fintype V] [Fintype Y] (T : I → Payment.Task Y k)
        (M : SimpleGraph V) (R : I → Fin k → Y → Finset V) (Z : Type u) [Fintype Z]
        (tasks : Z → Cut.Draw.Task V), Post T M R d q t →
        ∀ Q : I → SimpleGraph Y, LabelFilter T M R d Q →
        (∀ i v, ((T i).Q.degree v : ℝ) ≤ 4*q) →
        (∀ i, PoolStart (T i).J (T i).Q (T i).A (T i).B d t) →
        Checked tasks (tau d) (width d) (width d*togetherCost d/2) →
          ∃ (n : ℕ) (a : Fin n → I) (l r : Fin n → Y) (f : V → Bool) (P : Finset (Link V n)),
            FilteredMatching T M R d q t Q a l r f P ∧ ∀ z, (tasks z).good f := by
  obtain ⟨H,run⟩ := simultaneous_scores.{u}
  refine ⟨H,?_⟩
  intro d k q t g hh s I V Y fI fV fY T M R Z fZ tasks b Q fil ht w e
  obtain ⟨n,a,l,r,h⟩ := labels Q
  have hc := (b.checked s g w).join e
  have he : 0 ≤ togetherCost d := by unfold togetherCost; positivity
  have hn := mul_le_mul_of_nonneg_right s.scope_bound.2 he
  have ht' := hc.weaken le_rfl (by linarith only [hn] :
    (n0 d:ℝ)^3 * togetherCost d + width d*togetherCost d/2 ≤ width d*togetherCost d)
  have hk := s.positive
  have hp := s.large.tau
  have hf := s.fee_bound.trans_lt s.test_small
  have hu : meanDegree d k ≤ exp (height d) :=
    s.cap.trans (le_trans (by linarith only [hk]) s.k_large)
  obtain ⟨f,P,hf,hs,hP⟩ := run (height d) (meanDegree d k) (tau d) (20*k)
    (width d) (width d*togetherCost d) hh s.lower hu hp.1 hp.2 (by positivity)
    (by linarith only [hk,s.test_width]) hf (by unfold width; positivity) s.group_risk
    V n M _ _ (Index T) _ _ _ _ (b.filtered_initial s fil h ht) (b.filtered_cap s fil h) ht'
  refine ⟨n,a,l,r,f,P,⟨h,b.read (fun z ↦ hf (.inl z)),?_,hs,
    fun i u ↦ hP.missed ⟨i,.inl u⟩⟩,fun z ↦ hf (.inr z)⟩
  refine ⟨hP.subset,hP.matching,hP.linear,fun i ↦ (hP.missed i).trans ?_⟩
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (filteredSizes_le s i) (by norm_num)) s.pos.le

variable {f : V → Bool} {P : Finset (Link V n)}

/-- The chosen marks satisfy the weighted degree estimate at every label
and every token which was not marked as a port. -/
theorem FilteredMatching.degrees (h : FilteredMatching T M R d q t Q a l r f P)
    (b : Post T M R d q t) (s : StageSize d k q) (fil : LabelFilter T M R d Q)
    (y : Point V n) (hy : ∀ x, Sum.inr x = y → ∃ i c u, x ∈ R i c u) (hf : free f y) :
    |actualDegree (candidate M R a l r) (feeAt T d a l r) y f - meanDegree d k| ≤
      meanDegree d k / height d ^ 8 := by
  let A := candidate M R a l r
  let w : Link V n → ℝ := feeAt T d a l r
  let μ := meanDegree d k
  let m := (∑ e ∈ star A y, w e) * factor (tau d) y
  have hm : |m - μ| ≤ μ / height d ^ 9 := by
    unfold m
    cases y with
    | inl j => exact b.filtered_label_mean s fil h.toLists j
    | inr x =>
      obtain ⟨i,c,u,hx⟩ := hy x rfl
      exact b.filtered_token_mean s fil h.toLists hx
  have hs : μ / height d ^ 9 ≤ μ / height d ^ 8 / 2 := by
    have hp := s.pos
    have hx : 0 < μ := s.mean_pos
    field_simp
    linarith only [s.height_big]
  change |(∑ e ∈ star (retain A f) y, w e) - μ| ≤ μ / height d ^ 8
  rw [← score_eq _ _ hf]
  have hh : |score A w y f - m| ≤ μ / height d ^ 8 / 2 := h.scores y
  exact (abs_sub_le _ m _).trans (by linarith only [hh,hm,hs])

end LinearArboricity.Cycles.StageRanks
