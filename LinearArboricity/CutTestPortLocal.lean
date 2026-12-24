import LinearArboricity.CutTestPortTogether
import LinearArboricity.CutTransferRankMark

/-!
Weighted local lemma for the simultaneous marking step. A test may
read many bits, and different families have different failure rates.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cut.Draw

open Sampling LocalLemma

variable {V I J : Type*} [Fintype V] [Fintype I] [Fintype J] {p b c R : ℝ}

structure Task (V : Type*) where
  good : (V → Bool) → Prop
  scope : Finset V
  risk : ℝ

noncomputable def Task.bad (T : Task V) (x : V → Bool) : ℝ := if T.good x then 0 else 1

structure Task.Checked (T : Task V) (p : ℝ) : Prop where
  lo : 0 ≤ T.risk
  hi : T.risk < 1
  reads : Reads T.bad T.scope
  fail : mean (weight (fun _ : V ↦ coin p)) T.bad ≤ T.risk/2

noncomputable def load (T : I → Task V) (v : V) :=
  ∑ i ∈ univ.filter (fun i ↦ v ∈ (T i).scope), (T i).risk

structure Checked (T : I → Task V) (p R b : ℝ) : Prop where
  valid : ∀ i, (T i).Checked p
  row : ∀ i, ((T i).scope.card : ℝ) ≤ R
  col : ∀ v, load T v ≤ b

variable {T : I → Task V} {U : J → Task V}

lemma Checked.join (a : Checked T p R b) (d : Checked U p R c) :
    Checked (Sum.elim T U) p R (b+c) := by
  refine ⟨fun i ↦ by cases i; exact a.valid _; exact d.valid _,
    fun i ↦ by cases i; exact a.row _; exact d.row _,fun v ↦ ?_⟩
  have hh : load (Sum.elim T U) v = load T v + load U v := by
    simp only [load,sum_filter,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  exact hh.le.trans (add_le_add (a.col v) (d.col v))

omit [Fintype I] in
lemma risk_prod {w : I → ℝ} (a : ∀ i, 0 ≤ w i ∧ w i < 1) (S : Finset I) :
    1 - ∑ i ∈ S, w i ≤ ∏ i ∈ S, (1 - w i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (a i).2.le))
    linarith only [mul_nonneg (a i).1 (sum_nonneg (s := S) fun j _ ↦ (a j).1)]

lemma Checked.choose (a : Checked T p R b) (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : 0 ≤ b)
    (hc : R*b ≤ 1/2) : ∃ x, ∀ i, (T i).good x := by
  let L (v : V) := univ.filter fun i ↦ v ∈ (T i).scope
  let N (i) := (T i).scope.biUnion L
  let w (i) := (T i).risk
  have hw i : 0 ≤ w i ∧ w i < 1 := ⟨(a.valid i).lo,(a.valid i).hi⟩
  have he (i j : I) (_ : i ≠ j) (hn : i ∉ N j) :
      Disjoint (T i).scope (T j).scope := by
    exact disjoint_left.mpr fun v h h' ↦ hn
      (mem_biUnion.mpr ⟨v,h',mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  have hn (i) : ∑ j ∈ N i, w j ≤ 1/2 := by
    have hh : ∑ j ∈ N i, w j ≤ ∑ v ∈ (T i).scope, load T v := by
      simp only [load,sum_filter]
      rw [sum_comm]
      have h₀ (j : I) (v : V) : 0 ≤ (if v ∈ (T j).scope then (T j).risk else 0) := by
        split
        · exact (hw j).1
        · exact le_rfl
      refine le_trans (sum_le_sum (fun j hj ↦ ?_))
        (sum_le_sum_of_subset_of_nonneg (subset_univ (N i)) (fun j _ _ ↦
          sum_nonneg fun v _ ↦ h₀ j v))
      obtain ⟨v,hv,hj'⟩ := mem_biUnion.mp hj
      refine le_trans ?_ (single_le_sum (f := fun u ↦ if u ∈ (T j).scope then (T j).risk else 0)
        (fun u _ ↦ h₀ j u) hv)
      dsimp only
      rw [if_pos (mem_filter.mp hj').2]
    refine hh.trans ((sum_le_sum (fun v _ ↦ a.col v)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (a.row i) hb).trans hc
  have hf i : mean (weight (fun _ : V ↦ coin p)) (T i).bad ≤ w i * ∏ j ∈ N i, (1-w j) := by
    refine (a.valid i).fail.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (le_trans (by linarith only [hn i])
      (risk_prod hw (N i))) (hw i).1
  obtain ⟨x,_,hx⟩ := independent_inputs id (fun _ : V ↦ coin p)
    (fun _ ↦ coin_pos hp hp') (fun _ ↦ coin_sum _) (fun i ↦ (T i).bad)
    (fun _ _ ↦ by simp only [Task.bad]; split <;> norm_num) (fun i ↦ (T i).scope)
    (fun i ↦ (a.valid i).reads) N (fun _ _ h h' ↦ (h h').elim) he w hw hf
  refine ⟨x,fun i ↦ ?_⟩
  by_contra hn
  have hi := hx i
  simp [sum_filter,Task.bad,hn] at hi

lemma Checked.uniform {K q : ℝ} (a : ∀ i, (T i).Checked p)
    (hr : ∀ i, ((T i).scope.card : ℝ) ≤ R)
    (hc : ∀ v, ((univ.filter fun i ↦ v ∈ (T i).scope).card : ℝ) ≤ K)
    (hq : 0 ≤ q) (he : ∀ i, (T i).risk ≤ q) :
    Checked T p R (K*q) := by
  refine ⟨a,hr,fun v ↦ ?_⟩
  refine le_trans (sum_le_sum (fun i _ ↦ he i)) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hc v) hq

lemma Checked.weaken (a : Checked T p R b) {R' : ℝ} (hr : R ≤ R') (hb : b ≤ c) :
    Checked T p R' c := ⟨a.valid,fun i ↦ (a.row i).trans hr,fun v ↦ (a.col v).trans hb⟩

end LinearArboricity.Cut.Draw

/-!
Weighted degrees as a family of rare events relevant to the marking.
-/

namespace LinearArboricity.Cycles.StageRanks

open Nibble Sampling LocalLemma Ranks Cut.Draw

attribute [local instance 2500] pointDec rankDec

universe u

variable {V I : Type u} [Fintype V] [Fintype I] {n : ℕ} {M : SimpleGraph V}
    {A : Fin n → SimpleGraph V} {w : Link V n → ℝ} {C : I → Finset (Point V n)}
    {m : I → ℝ} {h μ p K : ℝ}

noncomputable def fee (h μ K : ℝ) := 4 * exp (-((μ/h^8/2)^2/(4*K)))

noncomputable def demand (A : Fin n → SimpleGraph V) (w : Link V n → ℝ) (h μ p K : ℝ)
    (y : Point V n) : Cut.Draw.Task V where
  good x := |score A w y x - (∑ e ∈ star A y, w e) * factor p y| ≤ μ/h^8/2
  scope := StageRanks.scope A y
  risk := fee h μ K

lemma Initial.demand (a : Initial M A w C m h μ p)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : 0 ≤ μ) (hk : 0 < K)
    (hs : ∀ y, ((star A y).card : ℝ) ≤ K) (hr : fee h μ K < 1) :
    Checked (StageRanks.demand A w h μ p K) p (2*K) (3*K*fee h μ K) := by
  have hn : 0 ≤ fee h μ K := by unfold fee; positivity
  refine Checked.uniform (fun y ↦ ?_) (fun y ↦ ?_) (fun v ↦ ?_) hn (fun _ ↦ le_rfl)
  · refine ⟨hn,hr,?_,?_⟩
    · intro x x' he
      simp only [Cut.Draw.Task.bad,StageRanks.demand,score_reads A w y x x' he]
    · have he := score_tail a.weights a.separate a.pair hp hp' hk
        (by positivity : 0 ≤ μ/h^8/2) (hs y)
      have heq : (StageRanks.demand A w h μ p K y).bad =
          fun x ↦ if μ/h^8/2 < |score A w y x - (∑ e ∈ star A y, w e)*factor p y| then 1 else 0 := by
        funext x
        simp only [Cut.Draw.Task.bad,StageRanks.demand,← not_le,ite_not]
      rw [heq]
      simp only [StageRanks.demand,fee]
      linarith only [he]
  · refine le_trans (Nat.cast_le.mpr (scope_size A y)) ?_
    push_cast
    linarith only [hs y]
  · refine le_trans (Nat.cast_le.mpr (scope_occurs A v)) ?_
    push_cast
    linarith only [hs (.inr v)]

end LinearArboricity.Cycles.StageRanks

/-!
A single event checks the full family of cut tests and all weighted
degree tests for one color and one side. It reads only the bits
belonging to tokens on that side.
-/

namespace LinearArboricity.Cut.Draw

open Body Scale Sampling LocalLemma

variable {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    {T : V → Finset X} {W : V → A → ℝ} {d : ℕ} {t : ℝ} {n : ℕ}

noncomputable def togetherCost (d : ℕ) := 6 * exp (-(L3 d^9))

noncomputable def checkSide (T : V → Finset X) (W : V → A → ℝ) (d : ℕ) (t : ℝ) (n : ℕ) :
    Task X where
  good := Passed T W (L3 d^9) t (tau d) (2*tau d) n
  scope := univ.biUnion T
  risk := togetherCost d

omit [Fintype X] in
lemma Cells.checkSize (c : Cells T) (W : V → A → ℝ) (d : ℕ) (t : ℝ) (n : ℕ) :
    (checkSide T W d t n).scope.card ≤ Fintype.card V * 2 := by
  refine card_biUnion_le.trans ?_
  exact (sum_le_sum (fun v _ ↦ c.rows v)).trans (by simp)

omit [Fintype X] in
lemma checkReads (T : V → Finset X) (W : V → A → ℝ) (d : ℕ) (t : ℝ) (n : ℕ) :
    Reads (checkSide T W d t n).bad (checkSide T W d t n).scope := by
  intro x y he
  have hh (v) : mark T x v = mark T y v := by
    exact congrArg (fun S : Finset X ↦ (S.card : ℝ)) (filter_congr (fun u hu ↦ by
      rw [he _ (mem_biUnion.mpr ⟨v,mem_univ _,hu⟩)]))
  simp only [Task.bad,checkSide,Passed,Tests,shift,centered,hh]

lemma Cells.checked (c : Cells T) (w : Bounds W (L3 d^9) t) (g : Growth 60000000 d) (n : ℕ) :
    (checkSide T W d t n).Checked (tau d) := by
  have sc := mark_scale g (le_refl (L3 d^60))
  have hs : 18*(4/(2*tau d)^2) ≤ (L3 d^9)^9 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) sc.limits.cost
    have hp := sc.limits.pos
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ hp.le (by linarith only [hp]) _)
  have he : togetherCost d < 1 := by
    rw [togetherCost,exp_neg,← div_eq_mul_inv,div_lt_one (exp_pos _)]
    linarith only [Real.add_one_le_exp (L3 d^9),sc.limits.large]
  refine ⟨by change 0 ≤ togetherCost d; unfold togetherCost; positivity,he,checkReads T W d t n,?_⟩
  have h₁ := (c.independent sc.limits.pos.le sc.low).budget w hs n
  have hh (x : X → Bool) : (checkSide T W d t n).bad x ≤
      fee T W (L3 d^9) t (tau d) (2*tau d) n x := by
    unfold Task.bad
    split
    · exact fee_nonneg _ _ _ _ _ _ _ _
    · rename_i h
      exact le_of_not_gt (fun hf ↦ h (passed_of_fee hf))
  refine (mean_le (fun _ ↦ prod_nonneg fun _ _ ↦ coin_pos sc.limits.pos.le sc.low _) hh).trans
    (h₁.trans ?_)
  change 3 * exp (-(L3 d^9)) ≤ togetherCost d / 2
  rw [togetherCost]
  linarith

end LinearArboricity.Cut.Draw

/-!
Recording the coincidence test as a local event.
-/

namespace LinearArboricity.Cut.Draw

open Body Scale Sampling LocalLemma

variable {X C : Type*} [Fintype X] [Fintype C]
    {R S : C → Finset X} {p k : ℝ}

noncomputable def overlapCost (p k : ℝ) := 4 * exp (-(p^4*k))

noncomputable def overlap (R S : C → Finset X) (p k : ℝ) : Task X where
  good x := ((hits R S x).card : ℝ) ≤ 10*p^2*k
  scope := reads R S
  risk := overlapCost p k

lemma Neighbors.checked (a : Neighbors R S) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hk : (Fintype.card C : ℝ) ≤ k) (hl : 4 ≤ p^4*k) : (overlap R S p k).Checked p := by
  have hh : overlapCost p k < 1 := by
    rw [overlapCost,exp_neg,← div_eq_mul_inv,div_lt_one (exp_pos _)]
    linarith only [Real.add_one_le_exp (p^4*k),hl]
  refine ⟨by change 0 ≤ overlapCost p k; unfold overlapCost; positivity,hh,?_,?_⟩
  · intro x y he
    have hc : ((hits R S x).card : ℝ) = (hits R S y).card := read_hits R S x y he
    simp only [Task.bad,overlap,hc]
  · have he := a.together hp hp' hk
    have heq : (overlap R S p k).bad =
        fun x ↦ if 10*p^2*k < (hits R S x).card then 1 else 0 := by
      funext x
      simp only [Task.bad,overlap,← not_le,ite_not]
    rw [heq]
    simp only [overlap,overlapCost]
    linarith only [he]

end LinearArboricity.Cut.Draw

/-!
Select the marks while keeping all the other included requirements. Then
take the matching for the same outcome, with its control sets restricted
to unmarked tokens and the original labels.
-/

namespace LinearArboricity.Cycles.StageRanks

open Nibble Sampling LocalLemma Ranks Cut.Draw

attribute [local instance 2500] pointDec rankDec

universe u

variable {V I : Type u} [Fintype V] [Fintype I] {n : ℕ} {M : SimpleGraph V}
    {A : Fin n → SimpleGraph V} {w : Link V n → ℝ} {C : I → Finset (Point V n)}
    {m : I → ℝ} {h μ p K : ℝ}

theorem simultaneous :
    ∃ H : ℝ, ∀ h μ p K R b : ℝ, H ≤ h → h^50 ≤ μ → μ ≤ exp h → 0 ≤ p → p ≤ 1 →
      0 < K → 2*K ≤ R → fee h μ K < 1 → 0 ≤ b → R*(3*K*fee h μ K+b) ≤ 1/2 →
      ∀ (V : Type u) [Fintype V] (n : ℕ) (M : SimpleGraph V)
        (A : Fin n → SimpleGraph V) (w : Link V n → ℝ)
        (I : Type u) [Fintype I] (C : I → Finset (Point V n)) (m : I → ℝ)
        (J : Type u) [Fintype J] (T : J → Cut.Draw.Task V),
        Initial M A w C m h μ p → (∀ y, ((star A y).card : ℝ) ≤ K) → Checked T p R b →
          ∃ x P, (∀ j, (T j).good x) ∧ Output M (retain A x) (activeControls C x) m h P := by
  obtain ⟨H,run⟩ := matching_after_marks.{u}
  refine ⟨H,?_⟩
  intro h μ p K R b hh hm he hp hp' hk hR hf hb hl V fV n M A w I fI C m J fJ T a hs ht
  have hd := a.demand hp hp' ((by positivity : 0 ≤ h^50).trans hm) hk hs hf
  have ht' := (hd.weaken hR le_rfl).join ht
  have hn : 0 ≤ 3*K*fee h μ K+b := by unfold fee; positivity
  obtain ⟨x,hx⟩ := ht'.choose hp hp' hn hl
  obtain ⟨P,hP⟩ := run h μ p hh hm he V n M _ _ I _ _ x a (fun y ↦ hx (.inl y))
  exact ⟨x,P,fun j ↦ hx (.inr j),hP⟩

end LinearArboricity.Cycles.StageRanks
