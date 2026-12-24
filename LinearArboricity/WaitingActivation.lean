import LinearArboricity.WaitingDivision

/-! Independent activation followed by a uniform choice of a division.
Choosing an unused division at inactive vertices simplifies the product. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Terminal
open LocalLemma Sampling

variable {V D : Type*} [Fintype V] [Fintype D] [Nonempty D]
    {p a t u H : ℝ} {S : Finset V} {s : V → ℝ} {z : V → D}

noncomputable def law (p : ℝ) (x : Bool × D) : ℝ := coin p x.1 / Fintype.card D

omit [Nonempty D] in
lemma law_pos (hp : 0 ≤ p) (hp' : p ≤ 1) (x : Bool × D) :
    0 ≤ law p x := div_nonneg (coin_pos hp hp' _) (Nat.cast_nonneg _)

lemma law_sum (p : ℝ) : ∑ x : Bool × D, law p x = 1 := by
  have hp : (Fintype.card D : ℝ) ≠ 0 := by positivity
  rw [Fintype.sum_prod_type]
  simp only [law, sum_const, nsmul_eq_mul, card_univ, mul_div_cancel₀ _ hp, coin_sum]

noncomputable def sample (S : Finset V) (s : V → ℝ) (z : V → D) (x : V → Bool × D) :=
  ∑ v ∈ S, if x v = (true,z v) then s v else 0

omit [Fintype V] [Fintype D] [Nonempty D] in
lemma sample_read (S : Finset V) (s : V → ℝ) (z : V → D) :
    Reads (sample S s z) S := by
  intro x y he
  exact sum_congr rfl fun v hv => by rw [he v hv]

omit [Fintype V] [Fintype D] [Nonempty D] in
lemma sample_change (hs : ∀ v ∈ S, 0 ≤ s v ∧ s v ≤ a) (z : V → D) :
    Changes (sample S s z) S (fun _ => a) := by
  intro j hj x y he
  unfold sample
  rw [← sum_sub_distrib, sum_eq_single_of_mem j hj]
  · have hh := hs j hj
    rw [abs_le]
    split <;> split <;> constructor <;> linarith only [hh.1, hh.2]
  · intro v _ hv
    rw [he v hv, sub_self]

lemma sample_mean (S : Finset V) (s : V → ℝ) (z : V → D) (p : ℝ) :
    mean (weight (fun _ : V => law (D := D) p)) (sample S s z) =
      p / Fintype.card D * ∑ v ∈ S, s v := by
  unfold sample
  rw [Cut.mean_sum, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [mean_coordinate (p := fun _ : V => law (D := D) p)
    (fun _ => law_sum _) v (fun x => if x = (true,z v) then s v else 0)]
  simp [mean, law, coin]

lemma sample_tail (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hs : ∀ v ∈ S, 0 ≤ s v ∧ s v ≤ a) (z : V → D) (ht : 0 ≤ t)
    (hh : H + t^2/8*(S.card * a^2) ≤ t*(p / Fintype.card D * (∑ v ∈ S, s v) - u)) :
    mean (weight (fun _ : V => law (D := D) p))
      (fun x => if sample S s z x < u then 1 else 0) ≤ 2 * exp (-H) := by
  have hh' : H + t^2/8*(∑ _v ∈ S, a^2) ≤
      t*(p / Fintype.card D * (∑ v ∈ S, s v) - u) := by
    simpa [nsmul_eq_mul] using hh
  refine hoeffding_tail (fun _ => law_pos hp hp') (fun _ => law_sum _)
    (sample_read S s z) (sample_change hs z) ht hh' _ ?_
  intro x hx
  rw [sample_mean, abs_sub_comm]
  exact (sub_le_sub_left (le_of_lt hx) _).trans (le_abs_self _)

noncomputable def active (S : Finset V) (x : V → Bool × D) := Transfer.hits S fun v => (x v).1

lemma marginal (f : (V → Bool) → ℝ) (p : ℝ) :
    mean (weight (fun _ : V => law (D := D) p)) (fun x => f (fun v => (x v).1)) =
      mean (weight (fun _ : V => coin p)) f := by
  let e : (V → Bool × D) ≃ (V → Bool) × (V → D) :=
    ⟨fun x => (fun v => (x v).1,fun v => (x v).2),
      fun z => fun v => (z.1 v,z.2 v), fun _ => rfl, fun _ => rfl⟩
  let g (z : (V → Bool) × (V → D)) :=
    (weight (fun _ : V => coin p) z.1 * f z.1) / (Fintype.card D : ℝ) ^ Fintype.card V
  have he (x : V → Bool × D) :
      weight (fun _ : V => law (D := D) p) x * f (fun v => (x v).1) = g (e x) := by
    simp only [g, e, Equiv.coe_fn_mk, weight, law, prod_div_distrib, prod_const,
      card_univ, div_mul_eq_mul_div]
  unfold mean
  simp_rw [he]
  rw [Equiv.sum_comp e g, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  dsimp only [g]
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Nat.cast_pow]
  exact mul_div_cancel₀ _ (by positivity)

lemma active_tail (S : Finset V) (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t)
    (hh : H^2 + p * exp t * S.card ≤ t * u) :
    mean (weight (fun _ : V => law (D := D) p))
      (fun x => if ¬ active S x ≤ u then 1 else 0) ≤ 2 * exp (-(H^2)) := by
  exact (marginal (D := D) (fun x => if ¬ Transfer.hits S x ≤ u then 1 else 0) p).le.trans
    (Transfer.hits_tail S hp hp' ht hh)

end LinearArboricity.Terminal
