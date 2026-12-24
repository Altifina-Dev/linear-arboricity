import LinearArboricity.WaitingRetain

/-! A return estimate by revealing part of a path. Unrevealed coordinates
are charged only for the specified pairs on the final segment. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Terminal
open LocalLemma Sampling

variable {V A I : Type*} [Fintype V] [Fintype A] [Fintype I] {p : V → A → ℝ}
    {δ : ℝ} {S : Finset V} {s : ℕ}

noncomputable def event {Ω : Type*} (P : Ω → Prop) (x : Ω) : ℝ := if P x then 1 else 0

lemma event_nn {Ω : Type*} (P : Ω → Prop) (x : Ω) : 0 ≤ event P x := by
  unfold event
  split <;> norm_num

lemma independent_pairs (hp : ∀ v a, 0 ≤ p v a) (ht : ∀ v, ∑ a, p v a = 1)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hs : s ≤ S.card) (pair : V → A → Prop)
    (h : ∀ v ∈ S, mean (p v) (event (pair v)) ≤ δ) :
    mean (weight p) (event (fun x => ∀ v ∈ S, pair v (x v))) ≤ δ^s := by
  let f v a := p v a * (if v ∈ S then event (pair v) a else 1)
  have he (x : V → A) : weight p x * event (fun x => ∀ v ∈ S, pair v (x v)) x =
      ∏ v, f v (x v) := by
    unfold f
    rw [prod_mul_distrib]
    refine congrArg (fun z => weight p x * z) ?_
    by_cases hh : ∀ v ∈ S, pair v (x v)
    · rw [event,if_pos hh]
      symm
      exact prod_eq_one fun v _ => by by_cases hv : v ∈ S <;> simp [hv,event,hh]
    · rw [event,if_neg hh]
      push Not at hh
      obtain ⟨v,hv,hn⟩ := hh
      exact (prod_eq_zero (mem_univ v) (by simp [hv,event,hn])).symm
  unfold mean
  simp_rw [he]
  rw [← Fintype.prod_sum f]
  have hu (v) : ∑ a, f v a ≤ if v ∈ S then δ else 1 := by
    by_cases hv : v ∈ S
    · simpa [f,hv,mean] using h v hv
    · simp [f,hv,ht]
  have hn (v) : 0 ≤ ∑ a, f v a := sum_nonneg fun a _ => mul_nonneg (hp v a)
    (by split; exact event_nn _ _; exact zero_le_one)
  refine (prod_le_prod (fun v _ => hn v) (fun v _ => hu v)).trans ?_
  rw [← prod_filter, show (univ.filter fun v => v ∈ S) = S by ext; simp, prod_const]
  exact pow_le_pow_of_le_one hd hd' hs

lemma reveal (hp : ∀ v a, 0 ≤ p v a) (ht : ∀ v, ∑ a, p v a = 1)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hs : s ≤ S.card) (pair : V → A → Prop)
    (h : ∀ v ∈ S, mean (p v) (event (pair v)) ≤ δ)
    (pass seen : (V → A) → Prop)
    (he : ∀ x y, pass (mix S x y) → seen x ∧ ∀ v ∈ S, pair v (y v)) :
    mean (weight p) (event pass) ≤ mean (weight p) (event seen) * δ^s := by
  have hn x : 0 ≤ weight p x := prod_nonneg fun v _ => hp v _
  rw [← mean_mix ht S (event pass), ← mean_mul]
  refine mean_le hn fun x => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (independent_pairs hp ht hd hd' hs pair h)
    (event_nn seen x))
  rw [← mul_mean]
  refine mean_le hn fun y => ?_
  by_cases hh : pass (mix S x y)
  · obtain ⟨hx,hy⟩ := he x y hh
    simp [event,hh,hx]
    rw [if_pos hy]
  · rw [event, if_neg hh]
    exact mul_nonneg (event_nn _ _) (event_nn _ _)

end LinearArboricity.Terminal
