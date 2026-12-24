import LinearArboricity.CutTransferOutside

/-! Independent assignments of one or no candidate to each edge of a pool. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut.Assign

open LocalLemma

variable {V J : Type*} [Fintype V] [Fintype J] {tag : V → J} {w : V → ℝ} {a b t ε : ℝ}

structure Law (tag : V → J) (w : V → ℝ) : Prop where
  pos : ∀ i, 0 ≤ w i
  cap : ∀ j, ∑ i ∈ univ.filter (fun i ↦ tag i = j), w i ≤ 1

noncomputable def drop (tag : V → J) (w : V → ℝ) (j : J) : Option V → ℝ
  | none => 1 - ∑ i ∈ univ.filter (fun i ↦ tag i = j), w i
  | some i => if tag i = j then w i else 0

def selected (tag : V → J) (x : J → Option V) (v : V) := x (tag v) = some v

noncomputable def total (tag : V → J) (x : J → Option V) (S : Finset V) : ℝ :=
  ∑ v ∈ S, if selected tag x v then 1 else 0

noncomputable def risk (tag : V → J) (w : V → ℝ) (E : (J → Option V) → Prop) : ℝ :=
  mean (weight (drop tag w)) (fun x ↦ if E x then 1 else 0)

noncomputable def point (tag : V → J) (S : Finset V) (j : J) : Option V → ℝ
  | none => 0
  | some i => if tag i = j ∧ i ∈ S then 1 else 0

local notation "μ" => drop tag w

omit [Fintype J] [Fintype V] in
theorem total_point (x : J → Option V) (S : Finset V) (j : J) :
    (∑ i ∈ S.filter (fun i ↦ tag i = j), if selected tag x i then (1:ℝ) else 0) =
      point tag S j (x j) := by
  calc
    _ = ∑ i ∈ S.filter (fun i ↦ tag i = j), if x j = some i then (1:ℝ) else 0 := by
      exact sum_congr rfl fun i hi ↦ by
        by_cases he : x j = some i <;> simp [selected,(mem_filter.mp hi).2,he]
    _ = _ := by
      cases x j with
      | none => simp [point]
      | some v => simp [point, and_comm]

omit [Fintype V] in
theorem total_eq (x : J → Option V) (S : Finset V) :
    total tag x S = ∑ j, point tag S j (x j) := by
  unfold total
  rw [← sum_fiberwise S tag]
  exact sum_congr rfl fun j _ ↦ total_point _ _ _

omit [Fintype J] in
theorem Law.nonneg (h : Law tag w) (j : J) (v : Option V) : 0 ≤ μ j v := by
  cases v with
  | none => exact sub_nonneg.mpr (h.cap j)
  | some i => simp only [drop]; split <;> first | exact h.pos _ | exact le_rfl

omit [Fintype J] in
theorem drop_sum (j : J) : ∑ v, μ j v = 1 := by
  rw [Fintype.sum_option]
  simp only [drop, ← sum_filter]
  ring

omit [Fintype J] in
theorem Law.moment_one (h : Law tag w) (ht : |t| ≤ 1/4) (S : Finset V) (j : J) :
    ∑ v, μ j v * exp (t * point tag S j v) ≤
      exp ((t+4*t^2) * ∑ i ∈ S.filter (fun i ↦ tag i = j), w i) := by
  let c := ∑ i ∈ S.filter (fun i ↦ tag i = j), w i
  have hc : 0 ≤ c := sum_nonneg fun _ _ ↦ h.pos _
  have he : ∑ v, μ j v * exp (t * point tag S j v) = 1 + c * (exp t - 1) := by
    conv => rhs; lhs; rw [← drop_sum (tag := tag) (w := w) j]
    rw [Fintype.sum_option,Fintype.sum_option]
    have hs : c * (exp t - 1) =
        ∑ i, if i ∈ S ∧ tag i = j then w i * (exp t - 1) else 0 := by
      rw [← sum_filter]
      rw [show univ.filter (fun i ↦ i ∈ S ∧ tag i = j) = S.filter (fun i ↦ tag i = j) by ext; simp]
      exact sum_mul _ _ _
    rw [hs,add_assoc, ← sum_add_distrib]
    apply congrArg₂ (· + ·)
    · simp [point]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases h₁ : i ∈ S <;> by_cases h₂ : tag i = j <;> simp [h₁,h₂,drop,point]
    ring
  rw [he]
  have hm := Sampling.moment_one hc ht (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
  simp [Sampling.coin] at hm
  change _ ≤ exp ((t+4*t^2)*c)
  rw [show (t+4*t^2)*c = c*t + 4*c*t^2 by ring]
  linarith only [hm]

theorem Law.prob_nonneg (h : Law tag w) (x : J → Option V) : 0 ≤ weight μ x :=
  prod_nonneg fun _ _ ↦ h.nonneg _ _

theorem Law.moment (h : Law tag w) (ht : |t| ≤ 1/4) (S : Finset V) :
    mean (weight μ) (fun x ↦ exp (t * total tag x S)) ≤ exp ((t+4*t^2) * ∑ i ∈ S, w i) := by
  let F (j : J) (u : Option V) := μ j u * exp (t * point tag S j u)
  have he (x : J → Option V) : weight μ x * exp (t * total tag x S) = ∏ j, F j (x j) := by
    unfold F weight
    rw [total_eq, mul_sum, Real.exp_sum, prod_mul_distrib]
  unfold mean
  simp_rw [he]
  rw [← Fintype.prod_sum F, ← sum_fiberwise S tag w, mul_sum, Real.exp_sum]
  exact prod_le_prod (fun _ _ ↦ sum_nonneg fun _ _ ↦
    mul_nonneg (h.nonneg _ _) (exp_pos _).le) (fun j _ ↦ h.moment_one ht S j)

theorem Law.tail (h : Law tag w) (ht : |t| ≤ 1/4) (S : Finset V)
    (E : (J → Option V) → Prop) (a : ℝ) (he : ∀ x, E x → a ≤ t * total tag x S) :
    risk tag w E ≤ exp ((t+4*t^2) * (∑ i ∈ S, w i) - a) := by
  rw [exp_sub, le_div_iff₀ (exp_pos _)]
  refine le_trans ?_ (h.moment ht S)
  unfold risk mean
  rw [sum_mul]
  refine sum_le_sum fun x _ ↦ ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (h.prob_nonneg x)
  dsimp only
  split
  · rename_i hx
    rw [one_mul]
    exact exp_le_exp.mpr (he x hx)
  · rw [zero_mul]
    exact (exp_pos _).le


theorem Law.union (h : Law tag w) {I : Type*} (S : Finset I)
    (E : I → (J → Option V) → Prop) (b : I → ℝ)
    (he : ∀ i ∈ S, risk tag w (E i) ≤ b i) (A : (J → Option V) → Prop)
    (ha : ∀ x, A x → ∃ i ∈ S, E i x) : risk tag w A ≤ ∑ i ∈ S, b i := by
  refine le_trans ?_ (sum_le_sum he)
  unfold risk mean
  rw [sum_comm (s := S)]
  apply sum_le_sum
  intro x _
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (h.prob_nonneg x)
  dsimp only
  split
  · rename_i hx
    obtain ⟨i,hi,he⟩ := ha x hx
    have hh := single_le_sum (f := fun i ↦ if E i x then (1:ℝ) else 0)
      (fun _ _ ↦ by dsimp only; split <;> simp) hi
    dsimp only at hh
    rwa [if_pos he] at hh
  · exact sum_nonneg fun _ _ ↦ by split <;> simp

theorem Law.bound (h : Law tag w) (S : Finset V) (hp : 0 < ε) (he : ε ≤ 1) :
    risk tag w (fun x ↦ ¬ |total tag x S - (∑ i ∈ S, w i)| ≤ ε * (∑ i ∈ S, w i)) ≤
      2 * exp (-ε^2/16 * ∑ i ∈ S, w i) := by
  let m := ∑ i ∈ S, w i
  let E (u : Bool) (x : J → Option V) :=
    if u then (1+ε)*m < total tag x S else total tag x S < (1-ε)*m
  have ht : |ε/8| ≤ 1/4 := by rw [abs_of_pos (by positivity)]; linarith
  have hh (i : Bool) : risk tag w (E i) ≤ exp (-ε^2/16 * m) := by
    cases i
    · have ha : |-(ε/8)| ≤ 1/4 := by rwa [abs_neg]
      refine le_trans (h.tail ha S (E false) (-(ε/8) * ((1-ε)*m)) ?_) ?_
      · intro x hx
        exact mul_le_mul_of_nonpos_left (le_of_lt (by simpa [E] using hx)) (by linarith)
      · apply le_of_eq
        congr 1
        unfold m
        ring
    · refine le_trans (h.tail ht S (E true) (ε/8 * ((1+ε)*m)) ?_) ?_
      · intro x hx
        exact mul_le_mul_of_nonneg_left (le_of_lt (by simpa [E] using hx)) (by positivity)
      · apply le_of_eq
        congr 1
        unfold m
        ring
  refine le_trans (h.union univ E (fun _ ↦ exp (-ε^2/16*m)) (fun i _ ↦ hh i) _ ?_) ?_
  · intro x hx
    rw [abs_le,not_and_or] at hx
    rcases hx with hx | hx
    · exact ⟨false,mem_univ _,by simp [E,m]; linarith⟩
    · exact ⟨true,mem_univ _,by simp [E,m]; linarith⟩
  · simp [m,two_mul]


def Light (A B : Finset V) := 0 < A.card + B.card ∧ A.card + B.card ≤ Fintype.card V

noncomputable def cost (b : ℝ) (P : Finset V × Finset V) :=
  if P = (∅,∅) then 0 else 2 * exp (-b * (P.1.card + (P.2.card : ℝ)))

theorem partition_sum (V : Type*) [Fintype V] (b : ℝ) :
    (∑ A : Finset V, exp (-b * A.card)) = (1 + exp (-b)) ^ Fintype.card V := by
  have hh := Fintype.prod_add (fun _ : V ↦ exp (-b)) (fun _ ↦ (1:ℝ))
  simpa only [prod_const,card_univ,one_pow,mul_one,one_mul,← Real.exp_nat_mul,add_comm,mul_comm]
    using hh.symm

theorem cost_sum (V : Type*) [Fintype V] (b : ℝ)
    (hb : 2*Fintype.card V * exp (-b) ≤ 1) :
    (∑ P : Finset V × Finset V, cost b P) ≤ 8*Fintype.card V * exp (-b) := by
  let n : ℝ := Fintype.card V
  let z := exp (-b)
  have hz : 0 < z := exp_pos _
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let f (P : Finset V × Finset V) := exp (-b * P.1.card) * exp (-b * P.2.card)
  have he (P : Finset V × Finset V) :
      cost b P = 2 * f P - if P = (∅,∅) then 2 else 0 := by
    by_cases h : P = (∅,∅)
    · simp [cost,f,h]
    · simp [cost,f,h,mul_add,exp_add]
  have hf : ∑ P, f P = ((1+z) ^ Fintype.card V)^2 := by
    rw [Fintype.sum_prod_type, sq, show z = exp (-b) from rfl, ← partition_sum, sum_mul_sum]
  have hm : ((1+z)^Fintype.card V)^2 ≤ exp (2*n*z) := by
    have hu := pow_le_pow_left₀ (by positivity : 0 ≤ 1+z)
      (by linarith only [Real.add_one_le_exp z] : 1+z ≤ exp z) (Fintype.card V)
    refine (pow_le_pow_left₀ (by positivity) hu 2).trans ?_
    rw [← Real.exp_nat_mul, sq, ← exp_add]
    apply Real.exp_le_exp.mpr
    unfold n
    exact le_of_eq (by ring)
  have hs : |2*n*z| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact hb
  have hl := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hs)
  simp_rw [he]
  rw [sum_sub_distrib, ← mul_sum,hf]
  simp only [sum_ite_eq',mem_univ,↓reduceIte]
  change 2 * ((1+z) ^ Fintype.card V)^2 - 2 ≤ 8*n*z
  have ht : 2*n*z ≤ 1 := hb
  linarith only [hm,hl,mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*n*z)]

end LinearArboricity.Cut.Assign
