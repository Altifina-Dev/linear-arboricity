import LinearArboricity.Moments

/-! Marginal Chernoff bounds for independent edge assignments. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Pool

open LocalLemma

variable {I J : Type*} [Fintype I] [Fintype J] {p : I → ℝ} {a t : ℝ}

structure Law (p : I → ℝ) : Prop where
  pos : ∀ i, 0 ≤ p i
  sum : ∑ i, p i = 1

noncomputable def chance (p : I → ℝ) (E : (J → I) → Prop) : ℝ :=
  mean (weight (fun _ : J => p)) (fun x => if E x then 1 else 0)

noncomputable def draw (w : J → ℝ) (i : I) (x : J → I) : ℝ :=
  ∑ j, if x j = i then w j else 0

lemma Law.nonneg (h : Law p) (x : J → I) : 0 ≤ weight (fun _ : J => p) x :=
  prod_nonneg fun _ _ => h.pos _

lemma Law.union (h : Law p) {α : Type*} {S : Finset α}
    (E : α → (J → I) → Prop) (b : α → ℝ)
    (hp : ∀ i ∈ S, chance p (E i) ≤ b i) (A : (J → I) → Prop)
    (ha : ∀ x, A x → ∃ i ∈ S, E i x) : chance p A ≤ ∑ i ∈ S, b i := by
  refine le_trans ?_ (sum_le_sum hp)
  unfold chance mean
  rw [sum_comm (s := S)]
  apply sum_le_sum
  intro x _
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (h.nonneg x)
  dsimp only
  split
  · rename_i hx
    obtain ⟨i, hi, he⟩ := ha x hx
    have hh := (single_le_sum (f := fun i => if E i x then (1 : ℝ) else 0)
      (fun _ _ => by dsimp only; split <;> simp) hi)
    dsimp only at hh
    rwa [if_pos he] at hh
  · exact sum_nonneg fun _ _ => by split <;> simp

lemma Law.single (h : Law p) (ht : |t| ≤ 1 / 4) (ha : 0 ≤ a) (ha' : a ≤ 4) (i : I) :
    (∑ k, p k * exp (t * if k = i then a else 0)) ≤ exp ((p i * t + 4 * p i * t ^ 2) * a) := by
  refine le_trans ?_ (Sampling.moment_one (h.pos i) ht ha ha')
  have hh : ∑ k ∈ univ.erase i, p k = 1 - p i := by
    rw [← h.sum, ← add_sum_erase _ p (mem_univ i)]
    ring
  rw [← add_sum_erase _ _ (mem_univ i), if_pos rfl]
  have he : ∑ k ∈ univ.erase i, p k * exp (t * if k = i then a else 0) = 1 - p i := by
    rw [← hh]
    exact sum_congr rfl fun k hk => by simp [(mem_erase.mp hk).1]
  rw [he]
  simp [Sampling.coin]

lemma Law.moment (h : Law p) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 4)
    (ht : |t| ≤ 1 / 4) (i : I) :
    mean (weight (fun _ : J => p)) (fun x => exp (t * draw w i x)) ≤
      exp ((p i * t + 4 * p i * t ^ 2) * ∑ j, w j) := by
  let f (j : J) (k : I) := p k * exp (t * if k = i then w j else 0)
  have he (x : J → I) : weight (fun _ : J => p) x * exp (t * draw w i x) =
      ∏ j, f j (x j) := by
    unfold f draw weight
    rw [mul_sum, Real.exp_sum, prod_mul_distrib]
  unfold mean
  simp_rw [he]
  rw [← Fintype.prod_sum f, mul_sum, Real.exp_sum]
  exact prod_le_prod (fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (h.pos _) (exp_pos _).le) (fun j _ => h.single ht (hw j).1 (hw j).2 i)

lemma Law.tail (h : Law p) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 4)
    (ht : |t| ≤ 1 / 4) (i : I) (E : (J → I) → Prop) (a : ℝ)
    (he : ∀ x, E x → a ≤ t * draw w i x) :
    chance p E ≤ exp ((p i * t + 4 * p i * t ^ 2) * (∑ j, w j) - a) := by
  rw [exp_sub, le_div_iff₀ (exp_pos _)]
  refine le_trans ?_ (h.moment w hw ht i)
  unfold chance mean
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (h.nonneg x)
  dsimp only
  split
  · rename_i hx
    rw [one_mul]
    exact exp_le_exp.mpr (he x hx)
  · rw [zero_mul]
    exact (exp_pos _).le

end LinearArboricity.Pool
