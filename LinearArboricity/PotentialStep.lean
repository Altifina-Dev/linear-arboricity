import LinearArboricity.PotentialTest

/-! A common estimate for the two experiments. At each step the
conditional mean of each edge factor is at most its preceding value. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Potential

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {U : Finset V}
    {x : V} {D : ℝ} {w : V → V → ℝ} {m s k g : ℕ}

open LocalLemma Real Sampling

variable {E : Finset (Sym2 V)} {a b t α p σ τ : ℝ}

private theorem sum_div {I : Type*} (S : Finset I) (f : I → ℝ) (b : ℝ) :
    (∑ i ∈ S, f i) / b = ∑ i ∈ S, f i / b := by
  simp only [div_eq_mul_inv,sum_mul]

theorem experiment {A : Type*} [Fintype A] {q : Sym2 V → A → ℝ}
    (hq : ∀ j y, 0 ≤ q j y) (ht : ∀ j, ∑ y, q j y = 1)
    (f : Sym2 V → A → ℝ) (hf : ∀ j y, 0 ≤ f j y)
    (hb : 0 < b) (ha : 0 < a) (hn : ((s*g : ℕ) : ℝ) ≤ t)
    {w : Sym2 V → ℝ} (h : ∀ x, ∑ r ∈ family G x s g E, value b w r ≤ 1)
    (hle : ∀ e ∈ E, mean (q e) (f e) ≤ w e) :
    Batch q (fun u => passes G E s g (b*a) (fun j => f j (u j)))
      (1/a) (((s*g+1 : ℕ) : ℝ)*(1/a)) t := by
  apply test hq ht f hf (mul_pos hb ha).le hn
  intro x
  apply le_trans _ (div_le_div_of_nonneg_right (h x) ha.le)
  rw [sum_div]
  refine sum_le_sum fun r hr => ?_
  unfold value
  rw [div_div]
  exact div_le_div_of_nonneg_right
    (prod_le_prod (fun j _ => sum_nonneg fun y _ => mul_nonneg (hq j y) (hf j y))
      (fun j hj => hle j ((mem_filter.mp hr).2 hj))) (mul_pos hb ha).le

theorem phi_ratio (hb : 0 < b) (h : ∀ x, phi G x s g E σ ≤ b) (x : V) :
    ∑ r ∈ family G x s g E, value b (fun _ => σ) r ≤ 1 := by
  simp only [value,prod_const,← sum_div,div_le_iff₀ hb,one_mul]
  exact h x

theorem child {F : Finset (Sym2 V)} {w : Sym2 V → ℝ} (hb : 0 < b)
    (h : passes G E s g b w) (hw : ∀ e, 0 ≤ w e) (hf : F ⊆ E)
    (he : ∀ e ∈ F, w e = τ) (x : V) : phi G x s g F τ ≤ b := by
  have hs : family G x s g F ⊆ family G x s g E := by
    intro r hr
    obtain ⟨ht,hh⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨ht,hh.trans hf⟩
  have hh : ∑ r ∈ family G x s g F, value b w r ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
      div_nonneg (prod_nonneg fun e _ => hw e) hb.le)).trans (h x).le
  simp only [value,← sum_div,div_le_iff₀ hb,one_mul] at hh
  apply le_trans _ hh
  apply sum_le_sum
  intro r hr
  rw [← prod_const]
  exact le_of_eq (prod_congr rfl fun e h => (he e ((mem_filter.mp hr).2 h)).symm)

end LinearArboricity.Potential
