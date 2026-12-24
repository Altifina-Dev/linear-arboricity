import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! The local lemma for sums (§3.2 of v44). The variables can be
nonnegative reals. The blocks need not be singletons. -/

open Finset
open scoped Classical

namespace LinearArboricity.LocalLemma

variable {ι : Type*} {K : Type*} {Ω : Type*}
  [Fintype K] [Fintype Ω]

noncomputable def mean (w f : Ω → ℝ) : ℝ := ∑ x, w x * f x

/-- Adjoining j can decrease f by at most pⱼ times its value on the
non-neighbors. The induction simultaneously compares all nested subsets. -/
theorem nested (β p : ι → ℝ) (N : ι → Finset ι) (f : Finset ι → ℝ)
    (hb : ∀ i, 0 ≤ β i ∧ β i < 1)
    (hp : ∀ i, p i ≤ β i * ∏ j ∈ N i, (1 - β j))
    (hf : ∀ s, 0 ≤ f s)
    (hstep : ∀ s j, j ∉ s → f s - f (insert j s) ≤ p j * f (s \ N j))
    (s : Finset ι) : ∀ a ⊆ s, (∏ i ∈ s \ a, (1 - β i)) * f a ≤ f s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro a ha
    by_cases h : s ⊆ a
    · rw [Subset.antisymm ha h]
      simp
    obtain ⟨j, hjs, hja⟩ := Finset.not_subset.mp h
    let t := s.erase j
    have ht : t ⊂ s := erase_ssubset hjs
    have hj : j ∉ t := notMem_erase _ _
    have hs : insert j t = s := insert_erase hjs
    have hat : a ⊆ t := fun i hi => mem_erase.mpr ⟨fun e => hja (e ▸ hi), ha hi⟩
    have hin : t \ (t \ N j) ⊆ N j := by
      intro i hi
      obtain ⟨hit, hi'⟩ := mem_sdiff.mp hi
      by_contra hn
      exact hi' (mem_sdiff.mpr ⟨hit, hn⟩)
    have hprod : (∏ i ∈ N j, (1 - β i)) ≤ ∏ i ∈ t \ (t \ N j), (1 - β i) := by
      conv_lhs => rw [← prod_sdiff hin]
      refine mul_le_of_le_one_left (prod_nonneg fun i _ => sub_nonneg.mpr (hb i).2.le) ?_
      exact prod_le_one (fun i _ => sub_nonneg.mpr (hb i).2.le)
        (fun i _ => sub_le_self _ (hb i).1)
    have h₁ := ih t ht (t \ N j) sdiff_subset
    have h₂ : (1 - β j) * f t ≤ f s := by
      have h₃ : p j * f (t \ N j) ≤ β j * f t := by
        calc
          _ ≤ (β j * ∏ i ∈ N j, (1 - β i)) * f (t \ N j) :=
            mul_le_mul_of_nonneg_right (hp j) (hf _)
          _ ≤ (β j * ∏ i ∈ t \ (t \ N j), (1 - β i)) * f (t \ N j) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (hb j).1) (hf _)
          _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₁ (hb j).1
      have h₄ := hstep t j hj
      rw [hs] at h₄
      linarith only [h₃, h₄]
    have he : s \ a = insert j (t \ a) := by
      ext i
      by_cases e : i = j
      · subst i
        simp [hjs, hja]
      · simp [t, e]
    rw [he, prod_insert (fun h => hj (mem_sdiff.mp h).1), mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih t ht a hat) (sub_nonneg.mpr (hb j).2.le)).trans h₂

variable (g : ι → K) (X : ι → Ω → ℝ)

noncomputable def slack (s : Finset ι) (x : Ω) (k : K) : ℝ :=
  max (1 - ∑ i ∈ s, if g i = k then X i x else 0) 0

noncomputable def score (s : Finset ι) (x : Ω) : ℝ := ∏ k, slack g X s x k

omit [Fintype Ω] in
theorem score_nonneg (s : Finset ι) (x : Ω) : 0 ≤ score g X s x :=
  prod_nonneg fun _ _ => le_max_right _ _

omit [Fintype Ω] [Fintype K] in
theorem slack_anti (hx : ∀ i x, 0 ≤ X i x) {a s : Finset ι} (ha : a ⊆ s)
    (x : Ω) (k : K) : slack g X s x k ≤ slack g X a x k := by
  refine max_le_max ?_ le_rfl
  exact sub_le_sub_left (sum_le_sum_of_subset_of_nonneg ha
    (fun i _ _ => by split; exact hx i x; exact le_rfl)) 1

omit [Fintype Ω] in
theorem score_step (hx : ∀ i x, 0 ≤ X i x)
    (s a : Finset ι) (j : ι) (hj : j ∉ s) (ha : a ⊆ s)
    (hgroup : ∀ i ∈ a, g i ≠ g j) (x : Ω) :
    score g X s x - score g X (insert j s) x ≤ X j x * score g X a x := by
  let k := g j
  let rest (t : Finset ι) := ∏ l ∈ univ.erase k, slack g X t x l
  have splitScore (t : Finset ι) :
      score g X t x = slack g X t x k * rest t :=
    (mul_prod_erase _ (slack g X t x) (mem_univ k)).symm
  have hr : rest (insert j s) = rest s := by
    refine prod_congr rfl fun l hl => ?_
    have hne : g j ≠ l := (mem_erase.mp hl).1.symm
    simp [slack, sum_insert hj, hne]
  have hv : slack g X a x k = 1 := by
    have hz : (∑ i ∈ a, if g i = k then X i x else 0) = 0 :=
      sum_eq_zero fun i hi => if_neg (hgroup i hi)
    simp [slack, hz]
  have hd : slack g X s x k - slack g X (insert j s) x k ≤ X j x := by
    unfold slack
    rw [sum_insert hj, if_pos (show g j = k from rfl)]
    apply sub_le_iff_le_add.mpr
    apply max_le
    · linarith only [le_max_left
        (1 - (X j x + ∑ i ∈ s, if g i = k then X i x else 0)) (0 : ℝ)]
    · exact add_nonneg (hx j x) (le_max_right _ _)
  have hn : 0 ≤ rest s := prod_nonneg fun _ _ => le_max_right _ _
  have hm : rest s ≤ rest a :=
    prod_le_prod (fun _ _ => le_max_right _ _) (fun l _ => slack_anti g X hx ha x l)
  rw [splitScore s, splitScore (insert j s), splitScore a, hv, one_mul, hr, ← sub_mul]
  exact (mul_le_mul_of_nonneg_right hd hn).trans (mul_le_mul_of_nonneg_left hm (hx j x))

/-- Joint independence from the variables outside the neighborhood, expressed
by factorization against any function determined by those variables. -/
def IndependentOff (w : Ω → ℝ) (N : ι → Finset ι) : Prop :=
  ∀ (j : ι) (Y : Ω → ℝ),
    (∀ x y, (∀ i, i ≠ j → i ∉ N j → X i x = X i y) → Y x = Y y) →
    mean w (fun x => X j x * Y x) = mean w (X j) * mean w Y

/-- The expected score decreases by at most the loss allowed in the induction. -/
theorem mean_step (hx : ∀ i x, 0 ≤ X i x) (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (N : ι → Finset ι) (hg : ∀ i j, i ≠ j → g i = g j → i ∈ N j)
    (hind : IndependentOff X w N) (s : Finset ι) (j : ι) (hj : j ∉ s) :
    mean w (score g X s) - mean w (score g X (insert j s)) ≤
      mean w (X j) * mean w (score g X (s \ N j)) := by
  have hn {i} (hi : i ∈ s \ N j) : i ≠ j := fun e => hj (e ▸ (mem_sdiff.mp hi).1)
  have hgroup : ∀ i ∈ s \ N j, g i ≠ g j := fun i hi e =>
    (mem_sdiff.mp hi).2 (hg i j (hn hi) e)
  rw [← hind j (score g X (s \ N j))]
  · unfold mean
    rw [← sum_sub_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (score_step g X hx _ _ _ hj sdiff_subset hgroup x) (hw x)
  · intro x y he
    refine prod_congr rfl fun k _ => ?_
    unfold slack
    congr 2
    exact sum_congr rfl fun i hi => by rw [he i (hn hi) (mem_sdiff.mp hi).2]

/-- The local lemma for sums. A positive-mass outcome satisfies *all*
blocks, even if some individual weights of outcomes are zero. -/
theorem for_sums [Fintype ι] (hx : ∀ i x, 0 ≤ X i x)
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (total : ∑ x, w x = 1)
    (N : ι → Finset ι) (hg : ∀ i j, i ≠ j → g i = g j → i ∈ N j)
    (hind : IndependentOff X w N) (β : ι → ℝ)
    (hb : ∀ i, 0 ≤ β i ∧ β i < 1)
    (hp : ∀ i, mean w (X i) ≤ β i * ∏ j ∈ N i, (1 - β j)) :
    ∃ x, 0 < w x ∧ ∀ k, (∑ i with g i = k, X i x) < 1 := by
  let f (s : Finset ι) := mean w (score g X s)
  have hn : ∀ s, 0 ≤ f s :=
    fun s => sum_nonneg fun x _ => mul_nonneg (hw x) (score_nonneg g X s x)
  have h0 : f ∅ = 1 := by simp [f, mean, score, slack, total]
  have h := nested β (fun i => mean w (X i)) N f hb hp hn
    (mean_step g X hx w hw N hg hind) univ ∅ (empty_subset _)
  have hpos : 0 < f univ := lt_of_lt_of_le
    (mul_pos (prod_pos fun i _ => sub_pos.mpr (hb i).2) (by rw [h0]; exact one_pos)) h
  have hex : ∃ x, 0 < w x * score g X univ x := by
    by_contra! hfail
    exact hpos.not_ge (sum_nonpos fun x _ => hfail x)
  obtain ⟨x, hxp⟩ := hex
  have hwx : 0 < w x := pos_of_mul_pos_left hxp (score_nonneg g X univ x)
  have hs : 0 < score g X univ x := pos_of_mul_pos_right hxp (hw x)
  refine ⟨x, hwx, fun k => ?_⟩
  by_contra! hfail
  rw [sum_filter] at hfail
  have zero : slack g X univ x k = 0 := max_eq_right (sub_nonpos.mpr hfail)
  exact hs.ne' (prod_eq_zero (mem_univ k) zero)

end LinearArboricity.LocalLemma
