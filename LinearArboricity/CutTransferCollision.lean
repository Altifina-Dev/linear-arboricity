import LinearArboricity.CutTestFailure

/-! Marginal intersection costs for independent choices of finite sets. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut.Collision

open LocalLemma

variable {U I : Type*} [Fintype U] [Fintype I] {A : I → Type*} [∀ i, Fintype (A i)]
    {p : ∀ i, A i → ℝ} {S : ∀ i, A i → Finset U}

theorem coordinate (hs : ∀ j, ∑ a, p j a = 1) (i : I) (f : ∀ j, A j → ℝ) :
    mean (weight p) (fun x ↦ f i (x i)) = mean (p i) (f i) := by
  let g (j : I) (a : A j) := p j a * if j = i then f j a else 1
  have he (x : ∀ j, A j) : weight p x * f i (x i) = ∏ j, g j (x j) := by
    unfold g
    rw [prod_mul_distrib]
    simp [weight]
  unfold mean
  simp_rw [he]
  rw [← Fintype.prod_sum g, ← mul_prod_erase _ _ (mem_univ i)]
  have ho : ∏ j ∈ univ.erase i, ∑ a, g j a = 1 := by
    refine prod_eq_one fun j hj ↦ ?_
    simp [g, (mem_erase.mp hj).1, hs]
  rw [ho, mul_one]
  simp [g]

theorem pair_mean (hs : ∀ j, ∑ a, p j a = 1) {i j : I} (hij : i ≠ j) (f : ∀ j, A j → ℝ) :
    mean (weight p) (fun x ↦ f i (x i) * f j (x j)) =
      mean (p i) (f i) * mean (p j) (f j) := by
  have hi := product_independence p hs (fun u x ↦ f u (x u)) (fun u ↦ {u})
    (fun u x y h ↦ congrArg (f u) (h u (mem_singleton_self _))) (fun _ ↦ ∅)
    (fun u v huv _ ↦ by simpa using huv.symm)
  rw [← coordinate hs i f, ← coordinate hs j f]
  exact hi i _ (fun x y h ↦ h j hij.symm (notMem_empty _))

noncomputable def hit (S : ∀ i, A i → Finset U) (v : U) (i : I) (a : A i) : ℝ :=
  if v ∈ S i a then 1 else 0

noncomputable def load (p : ∀ i, A i → ℝ) (S : ∀ i, A i → Finset U) (i : I) (v : U) :=
  mean (p i) (hit S v i)

noncomputable def charge (p : ∀ i, A i → ℝ) (S : ∀ i, A i → Finset U) (i j : I) :=
  ∑ v, load p S i v * load p S j v

noncomputable def conflict (S : ∀ i, A i → Finset U) (a : I × I) (x : ∀ j, A j) : ℝ :=
  if a.1 = a.2 then 0 else ∑ v, hit S v a.1 (x a.1) * hit S v a.2 (x a.2)

omit [Fintype U] [Fintype I] in
theorem load_nonneg (hp : ∀ i a, 0 ≤ p i a) (S : ∀ i, A i → Finset U) (i : I) (v : U) :
    0 ≤ load p S i v := sum_nonneg fun _ _ ↦ mul_nonneg (hp _ _) (by unfold hit; split <;> norm_num)

omit [Fintype I] in
theorem charge_nonneg (hp : ∀ i a, 0 ≤ p i a) (S : ∀ i, A i → Finset U) (i j : I) :
    0 ≤ charge p S i j := sum_nonneg fun _ _ ↦
  mul_nonneg (load_nonneg hp _ _ _) (load_nonneg hp _ _ _)

omit [Fintype I] in
theorem charge_swap (p : ∀ i, A i → ℝ) (S : ∀ i, A i → Finset U) (i j : I) :
    charge p S i j = charge p S j i := sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem conflict_mean (hp : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a, p i a = 1)
    (S : ∀ i, A i → Finset U) (a : I × I) :
    mean (weight p) (conflict S a) ≤ charge p S a.1 a.2 := by
  unfold conflict
  by_cases he : a.1 = a.2
  · simp only [if_pos he, Sampling.mean_const (weight_sum hs)]
    exact charge_nonneg hp _ _ _
  · simp only [if_neg he]
    rw [Cut.mean_sum]
    exact le_of_eq (sum_congr rfl fun v _ ↦ pair_mean hs he (hit S v))

omit [Fintype I] in
theorem load_sum (hp : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a, p i a = 1)
    {k : ℝ} (hk : ∀ i a, ((S i a).card : ℝ) ≤ k) (i : I) : ∑ v, load p S i v ≤ k := by
  unfold load
  rw [← Cut.mean_sum (p i) univ (fun a v ↦ hit S v i a)]
  refine le_trans (Sampling.mean_le (hp i) (g := fun _ ↦ k) fun a ↦ ?_)
    (Sampling.mean_const (hs i) _).le
  unfold hit
  rw [← sum_filter, filter_univ_mem, sum_const, nsmul_eq_mul, mul_one]
  exact hk _ _

theorem charge_sum (hp : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a, p i a = 1)
    {k b : ℝ} (hb : 0 ≤ b) (hk : ∀ i a, ((S i a).card : ℝ) ≤ k)
    (hl : ∀ v, ∑ j, load p S j v ≤ b) (i : I) : ∑ j, charge p S i j ≤ k*b := by
  unfold charge
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (load_sum hp hs hk i) hb)
  rw [sum_mul]
  exact sum_le_sum fun v _ ↦ by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hl v) (load_nonneg hp _ _ _)

end LinearArboricity.Cut.Collision
