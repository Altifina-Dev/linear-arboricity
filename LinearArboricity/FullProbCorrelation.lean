import LinearArboricity.FullProbSwap

/-! A function that can only increase when i is exchanged out has
nonpositive covariance with the indicator of including i. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.FullProb

open LocalLemma Sampling

variable {Ω : Type*} {i : Ω} {Y : Finset Ω → ℝ} {k : ℕ}

lemma exchange_pair (h : ∀ j U, j ∉ U → Y U ≤ Y (exchange i j U))
    (j : Ω) (U : Finset Ω) :
    hit i U * Y U + hit i (exchange i j U) * Y (exchange i j U) ≤
      hit j U * Y U + hit j (exchange i j U) * Y (exchange i j U) := by
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;>
    simp [hit,hi,hj,mem_exchange]
  · exact h j U hj
  · have hh := h j (exchange i j U) (by simp [mem_exchange,hi])
    rwa [exchange_twice] at hh

variable [Fintype Ω]

lemma avg_pair (h : ∀ j U, j ∉ U → Y U ≤ Y (exchange i j U)) (j : Ω) :
    average (lot Ω k) (fun U => hit i U * Y U) ≤
      average (lot Ω k) (fun U => hit j U * Y U) := by
  have hh := avg_le (s := lot Ω k) fun U _ => exchange_pair h j U
  have he (r : Ω) := avg_swap i j k (fun U => hit r U * Y U)
  rw [average,average,mean_add,mean_add] at hh
  unfold average at he ⊢
  rw [he i,he j] at hh
  linarith only [hh]

lemma avg_total (k : ℕ) (f : Finset Ω → ℝ) :
    ∑ j, average (lot Ω k) (fun U => hit j U * f U) = k * average (lot Ω k) f := by
  simp only [avg_sum,div_eq_mul_inv,← sum_mul,← mul_assoc]
  congr 1
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun U hU => ?_
  rw [← sum_mul,sum_hits,size,univ_inter,(mem_filter.mp hU).2]

lemma avg_hit (hk : k ≤ Fintype.card Ω) (i : Ω) :
    (Fintype.card Ω:ℝ) * average (lot Ω k) (hit i) = k := by
  have he (j : Ω) : average (lot Ω k) (hit j) = average (lot Ω k) (hit i) := by
    rw [← avg_swap i j k (hit j)]
    simp [hit,mem_exchange]
    rfl
  have hh := avg_total (Ω := Ω) k (fun _ => 1)
  have hc : average (lot Ω k) (fun _ => 1) = 1 := mean_const (onSet_total (lot_nonempty hk)) 1
  simp only [mul_one,hc] at hh
  rw [← hh,sum_congr rfl (fun j _ => he j),sum_const,card_univ,nsmul_eq_mul]

lemma avg_negative (hk : k ≤ Fintype.card Ω)
    (h : ∀ j U, j ∉ U → Y U ≤ Y (exchange i j U)) :
    average (lot Ω k) (fun U => hit i U * Y U) ≤
      average (lot Ω k) (hit i) * average (lot Ω k) Y := by
  letI : Nonempty Ω := ⟨i⟩
  have hn : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hh := sum_le_sum (s := univ) (fun j _ => avg_pair (k := k) h j)
  rw [sum_const,nsmul_eq_mul,card_univ,avg_total,← avg_hit hk i,mul_assoc] at hh
  exact le_of_mul_le_mul_left hh hn

end LinearArboricity.FullProb
