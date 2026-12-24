import LinearArboricity.CutTestMoment
import LinearArboricity.CutTransferRankOutput

/-!
For the marks of §11.2.1, the simulated degree of a token counts its joins
as though it had not been marked. This avoids conditioning on that token.
The simulated degree of a label is its actual surviving weighted degree.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Nibble Sampling LocalLemma Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {V : Type u} [Fintype V] {n : ℕ} {M : SimpleGraph V}
    {A : Fin n → SimpleGraph V} {w : Link V n → ℝ}
    {y : Point V n} {e : Link V n} {x : V → Bool} {p : ℝ}

def unmarked (G : SimpleGraph V) (x : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ x u = false ∧ x v = false
  symm _ _ h := ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless _ h := h.1.ne rfl

def retain (A : Fin n → SimpleGraph V) (x : V → Bool) (j : Fin n) :=
  unmarked (A j) x

def free (x : V → Bool) (y : Point V n) := ∀ u, Sum.inr u = y → x u = false

noncomputable def depends (y : Point V n) (e : Link V n) :=
  e.2.toFinset.filter fun v ↦ Sum.inr v ≠ y

noncomputable def scope (A : Fin n → SimpleGraph V) (y : Point V n) :=
  (star A y).biUnion (depends y)

def succeeds (y : Point V n) (e : Link V n) (x : V → Bool) :=
  ∀ v ∈ depends y e, x v = false

noncomputable def score (A : Fin n → SimpleGraph V) (w : Link V n → ℝ)
    (y : Point V n) (x : V → Bool) :=
  ∑ e ∈ star A y, w e * (if succeeds y e x then 1 else 0)

noncomputable def factor (p : ℝ) : Point V n → ℝ
  | .inl _ => (1-p)^2
  | .inr _ => 1-p

omit [Fintype V] in
lemma depends_mem {u : V} : u ∈ depends y e ↔ u ∈ e.2 ∧ Sum.inr u ≠ y := by
  simp [depends]

omit [Fintype V] in
lemma retain_le (A : Fin n → SimpleGraph V) (x : V → Bool) (j : Fin n) :
    retain A x j ≤ A j := fun _ _ h ↦ h.1

omit [Fintype V] in
lemma retained_edge (h : free x y) :
    e.2 ∈ (retain A x e.1).edgeSet ↔ e.2 ∈ (A e.1).edgeSet ∧ succeeds y e x := by
  obtain ⟨j,e⟩ := e
  induction e using Sym2.inductionOn with
  | _ u v =>
    change ((A j).Adj u v ∧ x u = false ∧ x v = false) ↔
      (A j).Adj u v ∧ succeeds y (j,s(u,v)) x
    refine and_congr_right fun _ ↦ ⟨?_,?_⟩
    · intro he w hw
      rcases Sym2.mem_iff.mp (depends_mem.mp hw).1 with rfl | rfl
      · exact he.1
      · exact he.2
    · intro he
      have hh (w : V) (hw : w ∈ s(u,v)) : x w = false := by
        by_cases h₀ : Sum.inr w = y
        · exact h w h₀
        · exact he w (depends_mem.mpr ⟨hw,h₀⟩)
      exact ⟨hh u (Sym2.mem_mk_left _ _),hh v (Sym2.mem_mk_right _ _)⟩

lemma retained_star (A : Fin n → SimpleGraph V) (h : free x y) :
    star (retain A x) y = (star A y).filter fun e ↦ succeeds y e x := by
  ext e
  simp only [Nibble.star,mem_filter,mem_triples,retained_edge h]
  tauto

lemma score_eq (A : Fin n → SimpleGraph V) (w : Link V n → ℝ) (h : free x y) :
    score A w y x = ∑ e ∈ star (retain A x) y, w e := by
  rw [retained_star _ h,sum_filter]
  exact sum_congr rfl fun e _ ↦ by split <;> simp_all

lemma inactive (A : Fin n → SimpleGraph V) (h : ¬ free x y) : star (retain A x) y = ∅ := by
  unfold free at h
  push Not at h
  obtain ⟨v,rfl,hv⟩ := h
  refine eq_empty_iff_forall_notMem.mpr ?_
  rintro ⟨j,e⟩ he
  induction e using Sym2.inductionOn with
  | _ u w =>
    obtain ⟨ha,hb⟩ := mem_filter.mp he
    have hh : (A j).Adj u w ∧ x u = false ∧ x w = false := mem_triples.mp ha
    rcases Sym2.mem_iff.mp (path_mem.mp hb) with rfl | rfl
    · exact hv hh.2.1
    · exact hv hh.2.2

lemma survives {A : Fin n → SimpleGraph V} (he : e ∈ star A y) (p : ℝ) :
    mean (weight (fun _ : V ↦ coin p)) (fun x ↦ if succeeds y e x then 1 else 0) = factor p y := by
  obtain ⟨j,e⟩ := e
  induction e using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨hu,hv⟩ := mem_filter.mp he
    have h₁ : (A j).Adj u v := mem_triples.mp hu
    cases y with
    | inl l =>
      have hh (x : V → Bool) : succeeds (Sum.inl l) (j,s(u,v)) x ↔ x u = false ∧ x v = false := by
        simp [succeeds,depends_mem,Sym2.mem_iff]
      simp_rw [hh]
      rw [mean_pair (p := fun _ : V ↦ coin p) (fun _ ↦ coin_sum _) h₁.ne
        (fun a b ↦ if a = false ∧ b = false then 1 else 0)]
      simp [factor,mean,coin,sq]
    | inr z =>
      rcases Sym2.mem_iff.mp (path_mem.mp hv) with he | he
      · subst u
        have hh (x : V → Bool) : succeeds (Sum.inr z) (j,s(z,v)) x ↔ x v = false := by
          simp [succeeds,depends_mem,Sym2.mem_iff,h₁.ne.symm]
        simp_rw [hh]
        rw [mean_coordinate (p := fun _ : V ↦ coin p) (fun _ ↦ coin_sum _) v
          (fun a ↦ if a = false then 1 else 0)]
        simp [factor,mean,coin]
      · subst v
        have hh (x : V → Bool) : succeeds (Sum.inr z) (j,s(u,z)) x ↔ x u = false := by
          simp [succeeds,depends_mem,Sym2.mem_iff,h₁.ne]
        simp_rw [hh]
        rw [mean_coordinate (p := fun _ : V ↦ coin p) (fun _ ↦ coin_sum _) u
          (fun a ↦ if a = false then 1 else 0)]
        simp [factor,mean,coin]

lemma score_mean (A : Fin n → SimpleGraph V) (w : Link V n → ℝ) (p : ℝ) (y : Point V n) :
    mean (weight (fun _ : V ↦ coin p)) (score A w y) =
      (∑ e ∈ star A y, w e) * factor p y := by
  unfold score mean
  simp only [mul_sum]
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun e he ↦ ?_
  change mean (weight (fun _ : V ↦ coin p)) (fun x ↦ w e * (if succeeds y e x then 1 else 0)) = _
  rw [mul_mean,survives he]

end LinearArboricity.Cycles.StageRanks

/-!
Each simulated degree reads at most two coordinates per incident triple.
A single coordinate can change at most two terms by the codegree bound.
-/

namespace LinearArboricity.Cycles.StageRanks

open Nibble Sampling LocalLemma Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {V : Type u} [Fintype V] {n : ℕ} {A : Fin n → SimpleGraph V} {w : Link V n → ℝ}
    {y : Point V n} {e : Link V n} {x x' : V → Bool} {p k u : ℝ}

omit [Fintype V] in
lemma succeeds_iff (h : ∀ v ∈ depends y e, x v = x' v) : succeeds y e x ↔ succeeds y e x' :=
  ⟨fun hs _ hv ↦ (h _ hv).symm.trans (hs _ hv),fun hs _ hv ↦ (h _ hv).trans (hs _ hv)⟩

lemma score_reads (A : Fin n → SimpleGraph V) (w : Link V n → ℝ) (y : Point V n) :
    Reads (score A w y) (scope A y) := by
  intro x x' h
  refine sum_congr rfl fun e he ↦ ?_
  rw [succeeds_iff (x' := x') (fun v hv ↦ h v (mem_biUnion.mpr ⟨e,he,hv⟩))]

lemma score_changes (A : Fin n → SimpleGraph V) (w : Link V n → ℝ) (y : Point V n)
    (hw : ∀ e, 0 ≤ w e ∧ w e ≤ 1) (ha : Pairwise fun i j ↦ Disjoint (A i).edgeSet (A j).edgeSet)
    (hb : ∀ j v, (A j).degree v ≤ 2) :
    Changes (score A w y) (scope A y) (fun _ ↦ 2) := by
  intro v hv x x' h
  have hn : y ≠ Sum.inr v := by
    obtain ⟨e,_,he⟩ := mem_biUnion.mp hv
    exact (depends_mem.mp he).2.symm
  let S := (star A y).filter fun e ↦ v ∈ depends y e
  have hc : S.card ≤ 2 := by
    refine le_trans (card_le_card ?_) (pair_bound ha hb y (.inr v) hn)
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_filter.mp h₁).1,(mem_filter.mp h₁).2,
      path_mem.mpr (depends_mem.mp h₂).1⟩
  have hd : (∑ e ∈ star A y, if v ∈ depends y e then (1:ℝ) else 0) ≤ 2 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hc
  unfold score
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun e _ ↦ ?_)).trans hd)
  by_cases he : v ∈ depends y e
  · rw [if_pos he,← mul_sub,abs_mul,abs_of_nonneg (hw e).1]
    exact mul_le_one₀ (hw e).2 (abs_nonneg _) (by split_ifs <;> norm_num)
  · have hh : succeeds y e x ↔ succeeds y e x' :=
      succeeds_iff (fun u hu ↦ h _ (fun h₀ ↦ he (h₀ ▸ hu)))
    simp only [if_neg he,hh,sub_self,abs_zero,le_refl]

lemma scope_size (A : Fin n → SimpleGraph V) (y : Point V n) :
    (scope A y).card ≤ (star A y).card * 2 := by
  have hc (e : Link V n) : (depends y e).card ≤ 2 := by
    refine (card_filter_le _ _).trans ?_
    rw [Sym2.card_toFinset]
    split <;> omega
  exact card_biUnion_le.trans ((sum_le_sum fun e _ ↦ hc e).trans (by simp))

lemma scope_occurs (A : Fin n → SimpleGraph V) (v : V) :
    (univ.filter fun y ↦ v ∈ scope A y).card ≤ (star A (.inr v)).card * 3 := by
  have hs : (univ.filter fun y ↦ v ∈ scope A y) ⊆ (star A (.inr v)).biUnion vertices := by
    intro y hy
    obtain ⟨e,he,hv⟩ := mem_biUnion.mp (mem_filter.mp hy).2
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨(mem_filter.mp he).1,
      path_mem.mpr (depends_mem.mp hv).1⟩,(mem_filter.mp he).2⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ he ↦ (triple_card _ (mem_filter.mp he).1).le

theorem score_tail (hw : ∀ e, 0 ≤ w e ∧ w e ≤ 1)
    (ha : Pairwise fun i j ↦ Disjoint (A i).edgeSet (A j).edgeSet)
    (hb : ∀ j v, (A j).degree v ≤ 2) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hk : 0 < k) (hu : 0 ≤ u) (hs : ((star A y).card : ℝ) ≤ k) :
    mean (weight (fun _ : V ↦ coin p))
      (fun x ↦ if u < |score A w y x - (∑ e ∈ star A y, w e) * factor p y| then 1 else 0) ≤
        2 * exp (-(u^2/(4*k))) := by
  have hc : ((scope A y).card : ℝ) ≤ k*2 := by
    refine le_trans (Nat.cast_le.mpr (scope_size A y)) ?_
    push_cast
    exact mul_le_mul_of_nonneg_right hs (by norm_num)
  have he : u^2/(4*k) + (u/(2*k))^2/8*(∑ _j ∈ scope A y, (2:ℝ)^2) ≤ (u/(2*k))*u := by
    rw [sum_const,nsmul_eq_mul]
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (by positivity))) ?_
    exact le_of_eq (by field_simp; ring)
  refine hoeffding_tail (fun _ ↦ coin_pos hp hp') (fun _ ↦ coin_sum _) (score_reads A w y)
    (score_changes A w y hw ha hb) (by positivity) he _ ?_
  intro x hx
  rw [score_mean]
  exact le_of_lt hx

end LinearArboricity.Cycles.StageRanks

/-!
Given the outcome of the mark tests, removing the marked tokens restricts
the control sets and leaves the hypotheses needed for the rank matching.
-/

namespace LinearArboricity.Cycles.StageRanks

open Nibble Sampling LocalLemma Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {V I : Type u} [Fintype V] [Fintype I] {n : ℕ} {M : SimpleGraph V}
    {A : Fin n → SimpleGraph V} {w : Link V n → ℝ} {C : I → Finset (Point V n)}
    {m : I → ℝ} {h μ p : ℝ} {x : V → Bool}

noncomputable def activeControls (C : I → Finset (Point V n)) (x : V → Bool) (i : I) :=
  (C i).filter (free x)

structure Initial (M : SimpleGraph V) (A : Fin n → SimpleGraph V) (w : Link V n → ℝ)
    (C : I → Finset (Point V n)) (m : I → ℝ) (h μ p : ℝ) : Prop where
  matching : ∀ x, M.degree x ≤ 1
  separate : Pairwise fun i j ↦ Disjoint (A i).edgeSet (A j).edgeSet
  ends : ∀ j x y, (A j).Adj x y → x ∈ M.support ∧ y ∈ M.support ∧ ¬M.Adj x y
  pair : ∀ j x, (A j).degree x ≤ 2
  weights : ∀ e, 0 ≤ w e ∧ w e ≤ 1
  upper : ∀ y, (∑ e ∈ star A y, w e) * factor p y ≤ μ + μ/h^9
  lower : ∀ i, ∀ y ∈ C i, μ - μ/h^9 ≤ (∑ e ∈ star A y, w e) * factor p y
  scale : ∀ i, μ ≤ m i
  controls : ∀ i, ((C i).card : ℝ) ≤ 10 * m i
  degree : ∀ y, ((star A y).card : ℝ) ≤ exp h
  occurs : ∀ y, ((univ.filter fun i ↦ y ∈ C i).card : ℝ) ≤ exp h
  size : ∀ i, ((C i).card : ℝ) ≤ exp h

def Scores (A : Fin n → SimpleGraph V) (w : Link V n → ℝ) (h μ p : ℝ) (x : V → Bool) :=
  ∀ y, |score A w y x - (∑ e ∈ star A y, w e) * factor p y| ≤ μ/h^8/2

theorem Initial.checked (a : Initial M A w C m h μ p) (hs : Scores A w h μ p x)
    (hh : 2 ≤ h) (hm : 0 ≤ μ) :
    Data M (retain A x) w (activeControls C x) m h μ := by
  have hc i : ((activeControls C x i).card : ℝ) ≤ (C i).card := Nat.cast_le.mpr (card_filter_le _ _)
  have hp : 0 < h := by linarith
  have h₀ : μ/h^9 ≤ μ/h^8/2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hh hm]
  refine ⟨a.matching,fun i j he ↦ (a.separate he).mono
    (edgeSet_mono (retain_le A x i)) (edgeSet_mono (retain_le A x j)),
    fun j u v e ↦ a.ends j u v (retain_le A x j e),fun j v ↦
    (degree_le_of_le (retain_le A x j)).trans (a.pair j v),a.weights,?_,?_,a.scale,
    fun i ↦ (hc i).trans (a.controls i),?_,?_,fun i ↦ (hc i).trans (a.size i)⟩
  · intro y
    by_cases hf : free x y
    · rw [← score_eq _ _ hf]
      linarith only [(abs_le.mp (hs y)).2,a.upper y,h₀]
    · rw [inactive A hf,sum_empty]
      positivity
  · intro i y hy
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
    rw [← score_eq _ _ h₂]
    linarith only [(abs_le.mp (hs y)).1,a.lower i y h₁,h₀]
  · intro y
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (a.degree y)
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_triples.mpr (edgeSet_mono (retain_le A x _)
      (mem_triples.mp h₁)),h₂⟩
  · intro y
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (a.occurs y)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hi).2).1⟩

theorem matching_after_marks :
    ∃ H : ℝ, ∀ h μ p : ℝ, H ≤ h → h^50 ≤ μ → μ ≤ exp h →
      ∀ (V : Type u) [Fintype V] (n : ℕ) (M : SimpleGraph V)
        (A : Fin n → SimpleGraph V) (w : Link V n → ℝ)
        (I : Type u) [Fintype I] (C : I → Finset (Point V n)) (m : I → ℝ) (x : V → Bool),
        Initial M A w C m h μ p → Scores A w h μ p x →
          ∃ P, Output M (retain A x) (activeControls C x) m h P := by
  obtain ⟨H,run⟩ := matching.{u}
  refine ⟨max H 2,?_⟩
  intro h μ p hh hm he V fV n M A w I fI C m x a hs
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hh
  exact run h μ h₁ hm he V n M _ _ I _ _ (a.checked hs h₂ ((by positivity : 0 ≤ h^50).trans hm))

end LinearArboricity.Cycles.StageRanks
