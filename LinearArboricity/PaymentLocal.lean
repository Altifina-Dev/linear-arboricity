import LinearArboricity.ChoiceProduct
import LinearArboricity.PoolUnion

/-! Local lemma for the payments. It suffices to control the sum
of the event weights at each independent input. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Payment
open LocalLemma

variable {I J A : Type*} [Fintype I] [Fintype J] [Fintype A]
  {p : J → A → ℝ} {β : I → ℝ} {read : I → Finset J}

omit [Fintype I] in
lemma small_product (hn : ∀ i, 0 ≤ β i) (hs : ∀ i, β i ≤ 1) (S : Finset I) :
    1 - ∑ i ∈ S, β i ≤ ∏ i ∈ S, (1 - β i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hs i)))
    linarith only [mul_nonneg (hn i) (sum_nonneg (s := S) fun j _ => hn j)]

noncomputable def column (read : I → Finset J) (j : J) : Finset I := univ.filter (j ∈ read ·)

omit [Fintype J] in
lemma column_product (hn : ∀ i, 0 ≤ β i) (hs : ∀ i, β i ≤ 1)
    (hc : ∀ j, ∑ i ∈ column read j, β i ≤ 1 / 2) (S : Finset J) :
    (1 / 2 : ℝ) ^ S.card ≤ ∏ i ∈ S.biUnion (column read), (1 - β i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    let T := S.biUnion (column read)
    rw [card_insert_of_notMem hj, pow_succ', biUnion_insert,
      ← prod_sdiff (show T ⊆ column read j ∪ T from subset_union_right)]
    have hh : ∑ i ∈ (column read j ∪ T) \ T, β i ≤ 1 / 2 :=
      (sum_le_sum_of_subset_of_nonneg (show (column read j ∪ T) \ T ⊆ column read j from
        fun i hi => (mem_union.mp (mem_sdiff.mp hi).1).resolve_right (mem_sdiff.mp hi).2)
        (fun i _ _ => hn i)).trans (hc j)
    refine mul_le_mul ((show (1:ℝ)/2 ≤ 1 - ∑ i ∈ (column read j ∪ T) \ T, β i
      by linarith only [hh]).trans (small_product hn hs _)) ih (by positivity) ?_
    exact prod_nonneg fun i _ => sub_nonneg.mpr (hs i)

theorem weighted (hw : ∀ j a, 0 ≤ p j a) (ht : ∀ j, ∑ a, p j a = 1)
    (X : I → (J → A) → ℝ) (hx : ∀ i x, 0 ≤ X i x)
    (hr : ∀ i x y, (∀ j ∈ read i, x j = y j) → X i x = X i y)
    (hn : ∀ i, 0 ≤ β i) (h0 : ∀ i, read i = ∅ → β i = 0)
    (hc : ∀ j, ∑ i ∈ column read j, β i ≤ 1 / 2)
    (hp : ∀ i, mean (weight p) (X i) * 2 ^ (read i).card ≤ β i) :
    ∃ x, (∀ j, 0 < p j (x j)) ∧ ∀ i, X i x < 1 := by
  let N := fun i => (read i).biUnion (column read)
  have he (i) : β i < 1 := by
    rcases (read i).eq_empty_or_nonempty with h | ⟨j, hj⟩
    · rw [h0 i h]; norm_num
    have hh : i ∈ column read j := mem_filter.mpr ⟨mem_univ _, hj⟩
    exact lt_of_le_of_lt ((single_le_sum (fun i _ => hn i) hh).trans (hc j)) (by norm_num)
  have hi (i k) (_ : i ≠ k) (h : i ∉ N k) : Disjoint (read i) (read k) := by
    exact disjoint_left.mpr fun j hj hj' => h
      (mem_biUnion.mpr ⟨j, hj', mem_filter.mpr ⟨mem_univ _, hj⟩⟩)
  have hu (i) : mean (weight p) (X i) ≤ β i * ∏ j ∈ N i, (1 - β j) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (column_product hn (fun i => (he i).le) hc (read i)) (hn i))
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    exact hp i
  obtain ⟨x, hpos, ha⟩ := independent_inputs id p hw ht X hx read hr N
    (fun _ _ hn he => (hn he).elim) hi β (fun i => ⟨hn i, he i⟩) hu
  refine ⟨x, fun j => lt_of_le_of_ne (hw j _) ?_, ?_⟩
  · intro hh
    exact hpos.ne' (prod_eq_zero (mem_univ j) hh.symm)
  · intro i
    simpa [id, sum_filter] using ha i

noncomputable def prob (p : J → A → ℝ) (hit : J → A → Prop) (j : J) :=
  ∑ a, if hit j a then p j a else 0

noncomputable def test (hit : J → A → Prop) (S : Finset J) (x : J → A) : ℝ :=
  if ∀ j ∈ S, hit j (x j) then 1 else 0

omit [Fintype J] in
lemma prob_nonneg (hw : ∀ j a, 0 ≤ p j a) (hit : J → A → Prop) (j : J) :
    0 ≤ prob p hit j := sum_nonneg fun a _ => by split <;> first | exact hw _ _ | exact le_rfl

lemma test_mean (ht : ∀ j, ∑ a, p j a = 1) (hit : J → A → Prop) (S : Finset J) :
    mean (weight p) (test hit S) = ∏ j ∈ S, prob p hit j := by
  let f (j : J) (a : A) := if j ∈ S then if hit j a then p j a else 0 else p j a
  have hh (x : J → A) : weight p x * test hit S x = ∏ j, f j (x j) := by
    unfold test
    split
    next h =>
      rw [mul_one]
      refine prod_congr rfl fun j _ => ?_
      unfold f
      split
      · exact (if_pos (h _ ‹j ∈ S›)).symm
      · rfl
    next h =>
      push_neg at h
      obtain ⟨j, hj, hn⟩ := h
      rw [mul_zero]
      exact (prod_eq_zero (mem_univ j) (by simp [f, hj, hn])).symm
  unfold mean
  simp_rw [hh]
  rw [← Fintype.prod_sum f, ← prod_sdiff (subset_univ S)]
  have he : ∏ j ∈ univ \ S, ∑ a, f j a = 1 := by
    exact prod_eq_one fun j hj => by simp [f, (mem_sdiff.mp hj).2, ht]
  rw [he, one_mul]
  exact prod_congr rfl fun j hj => by simp [f, hj, prob]

end LinearArboricity.Payment

/-! A generating function bounds the total weight of all small
bad events for a fixed test through a fixed coordinate. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Payment
open LocalLemma

variable {I J A : Type*} [Fintype I] [Fintype J] [Fintype A]
  {p : J → A → ℝ} {β : I → ℝ} {read : I → Finset J}

omit [Fintype J] in
lemma erase_injective (j : J) (S : Finset (Finset J)) (h : ∀ s ∈ S, j ∈ s) :
    Set.InjOn (fun s : Finset J => s.erase j) ↑S := by
  intro s hs t ht he
  exact (insert_erase (h s hs)).symm.trans ((congrArg (insert j) he).trans
    (insert_erase (h t ht)))

lemma weighted_subsets (q : J → ℝ) (hq : ∀ j, 0 ≤ q j) (S : Finset (Finset J)) :
    ∑ s ∈ S, ∏ u ∈ s, q u ≤ exp (∑ u, q u) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (show S ⊆ univ.powerset from fun s _ => mem_powerset.mpr (subset_univ _))
    (fun s _ _ => prod_nonneg fun j _ => hq j)) ?_
  rw [← prod_one_add, Real.exp_sum]
  exact prod_le_prod (fun j _ => add_nonneg zero_le_one (hq j)) fun j _ => by
    simpa [add_comm] using add_one_le_exp (q j)

noncomputable def charge (n : ℕ) (u : J → ℝ) (s : Finset J) :=
  if s.card = n+1 then ∏ j ∈ s, 2 * u j else 0

omit [Fintype J] in
lemma charge_nonneg {u : J → ℝ} (hu : ∀ j, 0 ≤ u j) (n : ℕ) (s : Finset J) :
    0 ≤ charge n u s := by
  unfold charge
  split
  · exact prod_nonneg fun j _ => mul_nonneg (by norm_num) (hu j)
  · exact le_rfl

lemma charge_column {u : J → ℝ} {a b : ℝ} {n : ℕ} (hu : ∀ j, 0 ≤ u j)
    (ha : 0 < a) (he : exp (2*a * ∑ j, u j) ≤ a^n * b) (j : J) :
    (∑ s : Finset J with j ∈ s, charge n u s) ≤ 2 * u j * b := by
  let S := (univ : Finset (Finset J)).filter (j ∈ ·)
  let T := S.filter (fun s => s.card = n+1)
  have hj (s) (hs : s ∈ T) : j ∈ s := (mem_filter.mp (mem_filter.mp hs).1).2
  let q (j : J) := 2*a*u j
  have hq (j : J) : 0 ≤ q j := mul_nonneg (by positivity) (hu _)
  have hh : ∑ s ∈ T, ∏ k ∈ s.erase j, q k ≤ a^n * b := by
    rw [← sum_image (f := fun s => ∏ k ∈ s, q k) (erase_injective j T hj)]
    refine (weighted_subsets q hq _).trans ?_
    unfold q
    rwa [← mul_sum]
  have hw (s) (hs : s ∈ T) : a^n * (∏ k ∈ s, 2 * u k) =
      2 * u j * ∏ k ∈ s.erase j, q k := by
    rw [← mul_prod_erase s (fun k => 2 * u k) (hj s hs), mul_left_comm]
    congr 1
    have hc : (s.erase j).card = n := by
      rw [card_erase_of_mem (hj s hs), (mem_filter.mp hs).2, Nat.add_sub_cancel]
    rw [← hc, ← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun k _ => by unfold q; ring
  change (∑ s ∈ S, charge n u s) ≤ _
  simp only [charge, ← sum_filter]
  apply le_of_mul_le_mul_left _ (pow_pos ha n)
  rw [mul_sum]
  refine le_trans (sum_le_sum fun s hs => (hw s hs).le) ?_
  rw [← mul_sum, mul_left_comm (a^n)]
  exact mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num) (hu _))


end LinearArboricity.Payment

/-! Simultaneous disjointness and upper bounds on relevant choices.
Input sets may be arbitrarily large. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Payment
open LocalLemma

variable {I J A : Type*} [Fintype I] [Fintype J] [Fintype A]
  {p : J → A → ℝ} {β : I → ℝ} {read : I → Finset J} {hit : I → J → A → Prop} {n : I → ℕ} {a b : I → ℝ}

omit [Fintype J] in
lemma per_input (hw : ∀ j v, 0 ≤ p j v) (ht : ∀ j, ∑ v, p j v = 1)
    (hc : ∀ j v, 0 < p j v → ∑ i with hit i j v, b i ≤ 1 / 4) (j : J) :
    ∑ i, 2 * prob p (hit i) j * b i ≤ 1 / 2 := by
  have hh (i : I) : 2 * prob p (hit i) j * b i =
      ∑ v, (2 * p j v) * (if hit i j v then b i else 0) := by
    rw [prob, mul_sum, sum_mul]
    exact sum_congr rfl fun v _ => by split <;> simp
  simp_rw [hh]
  rw [sum_comm]
  have hu (v : A) : (∑ i, (2 * p j v) * (if hit i j v then b i else 0)) ≤
      (2 * p j v) * (1/4) := by
    rw [← mul_sum, ← sum_filter]
    rcases (hw j v).eq_or_lt with he | hp
    · simp [← he]
    exact mul_le_mul_of_nonneg_left (hc j v hp) (mul_nonneg (by norm_num) hp.le)
  refine (sum_le_sum (s := univ) (fun v _ => hu v)).trans ?_
  rw [← sum_mul, ← mul_sum, ht]
  norm_num

lemma all_columns (hw : ∀ j v, 0 ≤ p j v) (ht : ∀ j, ∑ v, p j v = 1)
    (hc : ∀ j v, 0 < p j v → ∑ i with hit i j v, b i ≤ 1 / 4)
    (ha : ∀ i, 0 < a i)
    (he : ∀ i, exp (2*a i * ∑ j, prob p (hit i) j) ≤ a i ^ n i * b i) (j : J) :
    ∑ e ∈ column (@Prod.snd I (Finset J)) j, charge (n e.1) (prob p (hit e.1)) e.2 ≤ 1 / 2 := by
  rw [column, sum_filter, Fintype.sum_prod_type]
  refine le_trans ?_ (per_input hw ht hc j)
  refine sum_le_sum fun i _ => ?_
  simp only [← sum_filter]
  exact charge_column (prob_nonneg hw _) (ha i) (he i) j

theorem choose (hw : ∀ j v, 0 ≤ p j v) (ht : ∀ j, ∑ v, p j v = 1)
    (hc : ∀ j v, 0 < p j v → ∑ i with hit i j v, b i ≤ 1 / 4)
    (ha : ∀ i, 0 < a i)
    (he : ∀ i, exp (2*a i * ∑ j, prob p (hit i) j) ≤ a i ^ n i * b i) :
    ∃ x : J → A, (∀ j, 0 < p j (x j)) ∧ ∀ i, (univ.filter fun j => hit i j (x j)).card ≤ n i := by
  let X (e : I × Finset J) (x : J → A) := if e.2.card = n e.1 + 1 then
    test (hit e.1) e.2 x else 0
  let r : I × Finset J → Finset J := Prod.snd
  let w (e : I × Finset J) := charge (n e.1) (prob p (hit e.1)) e.2
  have hx (e x) : 0 ≤ X e x := by unfold X test; split_ifs <;> norm_num
  have hr (e x y) (hh : ∀ j ∈ r e, x j = y j) : X e x = X e y := by
    have hh' : (∀ j ∈ e.2, hit e.1 j (x j)) ↔ (∀ j ∈ e.2, hit e.1 j (y j)) :=
      forall_congr' fun j => forall_congr' fun hj => by rw [hh j hj]
    simp only [X, test, hh']
  have hn (e) : 0 ≤ w e := charge_nonneg (prob_nonneg hw _) _ _
  have h0 (e) (hh : r e = ∅) : w e = 0 := by
    change e.2 = ∅ at hh
    simp [w, charge, hh]
  have hp (e) : mean (weight p) (X e) * 2 ^ (r e).card ≤ w e := by
    unfold X w r charge
    split
    · rw [test_mean ht, prod_mul_distrib, prod_const, mul_comm]
    · simp [mean]
  obtain ⟨x, hpos, hs⟩ := weighted hw ht X hx hr hn h0 (all_columns hw ht hc ha he) hp
  refine ⟨x, hpos, fun i => ?_⟩
  by_contra! h
  obtain ⟨s, hsub, hs'⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
  have hh (j) (hj : j ∈ s) : hit i j (x j) := (mem_filter.mp (hsub hj)).2
  have := hs (i,s)
  have hx1 : X (i,s) x = 1 := by
    change (if s.card = n i + 1 then test (hit i) s x else 0) = 1
    rw [if_pos hs', test, if_pos hh]
  exact (lt_irrefl (1:ℝ)) (hx1 ▸ this)

end LinearArboricity.Payment

/-! Payment events of two kinds. A pair of choices may not use
the same unit. For a neighborhood or a protected interval only a
sufficiently large collection of choices is forbidden. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Payment
open LocalLemma

variable {I J A : Type*} [Fintype I] [Fintype J] [Fintype A]
  {p : J → A → ℝ} {β : I → ℝ} {read : I → Finset J} {K : Type*} [Fintype K] {hit : I → J → A → Prop} {n : I → ℕ}
    {unit : K → J → A → Prop} {B : ℝ}

lemma exp_one : exp 1 ≤ 3 := by
  have hh := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le
    (show |(1 : ℝ)| ≤ 1 by norm_num))
  linarith

lemma pair_cost {u : ℝ} (hu : u ≤ 1 / 256) :
    exp (2 * 128 * u) ≤ (128 : ℝ)^1 * (1/32) := by
  refine (exp_le_exp.mpr (show 2 * 128 * u ≤ 1 by linarith)).trans ?_
  linarith only [exp_one]

lemma family_cost {u : ℝ} {N : ℕ} (hB : 0 < B) (hN : 2 * log (8*B) ≤ N)
    (hu : 0 ≤ u) (hs : 12*u ≤ N) :
    exp (2 * exp 1 * u) ≤ exp 1 ^ N * (1/(8*B)) := by
  rw [← Real.exp_nat_mul, mul_one, ← Real.exp_log (show 0 < 8*B by positivity),
    one_div, ← exp_neg, ← exp_add, exp_le_exp]
  linarith only [hN, hs, mul_le_mul_of_nonneg_right exp_one hu]

lemma mixed (hw : ∀ j v, 0 ≤ p j v) (ht : ∀ j, ∑ v, p j v = 1)
    (hB : 0 < B)
    (hU : ∀ j v, 0 < p j v → (univ.filter fun k => unit k j v).card ≤ 4)
    (hC : ∀ j v, 0 < p j v → ((univ.filter fun i => hit i j v).card : ℝ) ≤ B)
    (hN : ∀ i, 2 * log (8*B) ≤ n i)
    (h1 : ∀ k, ∑ j, prob p (unit k) j ≤ 1 / 256)
    (h2 : ∀ i, 12 * ∑ j, prob p (hit i) j ≤ n i) :
    ∃ x : J → A, (∀ j, 0 < p j (x j)) ∧
      (∀ k, (univ.filter fun j => unit k j (x j)).card ≤ 1) ∧
      ∀ i, (univ.filter fun j => hit i j (x j)).card ≤ n i := by
  let r : K ⊕ I → J → A → Prop := Sum.elim unit hit
  let N : K ⊕ I → ℕ := Sum.elim (fun _ => 1) n
  let a : K ⊕ I → ℝ := Sum.elim (fun _ => 128) (fun _ => exp 1)
  let b : K ⊕ I → ℝ := Sum.elim (fun _ => 1/32) (fun _ => 1/(8*B))
  have hs (j v) (hp : 0 < p j v) : ∑ i with r i j v, b i ≤ 1/4 := by
    rw [sum_filter, Fintype.sum_sum_type]
    simp only [r, b, Sum.elim_inl, Sum.elim_inr, ← sum_filter, sum_const, nsmul_eq_mul]
    have hu : ((univ.filter fun k => unit k j v).card : ℝ) ≤ 4 := by
      exact_mod_cast hU j v hp
    have hc : ((univ.filter fun i => hit i j v).card : ℝ) * (1/(8*B)) ≤ 1/8 := by
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hC j v hp]
    linarith
  have ha (i) : 0 < a i := by cases i <;> simp [a, Real.exp_pos]
  have he (i) : exp (2 * a i * ∑ j, prob p (r i) j) ≤ a i ^ N i * b i := by
    cases i with
    | inl k => exact pair_cost (h1 k)
    | inr i =>
      exact family_cost hB (hN i) (sum_nonneg (fun j _ => prob_nonneg hw (hit i) j)) (h2 i)
  obtain ⟨x,hx,hr⟩ := choose hw ht hs ha he
  exact ⟨x, hx, fun k => hr (Sum.inl k), fun i => hr (Sum.inr i)⟩

end LinearArboricity.Payment
