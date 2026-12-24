import LinearArboricity.PaymentTested
import LinearArboricity.WaitingProtectMeasures

/-! Building the inputs of §10 from the unused edges and the
coarse tags of the waiting state, and the split statistics of §9. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting

universe u

attribute [local instance 2500] Body.adjDec

variable {V : Type u} [Fintype V] {d n z r : ℕ} {s C ι : ℝ} {M G H L : SimpleGraph V}
    {X W : Finset V} {U : Finset (Finset V)} {P : Finset (SimpleGraph V)} {ks : List ℕ}
    {i last : Fin ks.length} {Q : Fin ks.length → SimpleGraph V → SimpleGraph V}
    {D : ↥P → SimpleGraph V} {m : ↥P → Fin ks.length → V → ℕ} {b : ↥P → V → ℕ}
    {T : ↥P → Task V (ks.get i)}

lemma fall {a : ℕ} (h : Stage.Schedule a z ks n) (i : Fin ks.length) :
    (ks.get i : ℝ) ≤ decay i.val * z := by
  induction h with
  | stop => exact Fin.elim0 i
  | @step z k n ks hh _ ih =>
    cases i using Fin.cases with
    | zero =>
      have := hh.upper
      simpa [decay] using (show (k : ℝ) ≤ z by exact_mod_cast (show k ≤ z by omega))
    | succ j =>
      have hz := hh.lower
      have ha : ((z-k:ℕ) : ℝ) * 4 ≤ 3 * z := by
        exact_mod_cast (show (z-k)*4 ≤ 3*z by omega)
      have hd : 0 ≤ decay j.val := by unfold decay; positivity
      refine (ih j).trans ?_
      change decay j.val * ((z-k:ℕ) : ℝ) ≤ decay (j.val+1) * z
      rw [show decay (j.val+1) = decay j.val * (3/4) from pow_succ _ _]
      linarith only [mul_le_mul_of_nonneg_left ha hd]

structure Frame (d n z : ℕ) (s C ι : ℝ) (L : SimpleGraph V) (W X : Finset V)
    (P : Finset (SimpleGraph V)) (ks : List ℕ) (i last : Fin ks.length)
    (Q : Fin ks.length → SimpleGraph V → SimpleGraph V) (D : ↥P → SimpleGraph V)
    (m : ↥P → Fin ks.length → V → ℕ) (b : ↥P → V → ℕ) (T : ↥P → Task V (ks.get i)) : Prop where
  large : Pool.Large d
  schedule : Stage.Schedule (Stage.minimum d) z ks n
  identity : d = 2*z+1
  family : Body.Family L d P
  bounded : Body.Bounded L d
  pools : Pool.Pools P d W (Pool.time (tau d) n ks) last Q
  tags : ∀ j, Tagged j.val d n ks (m j) (b j)
  state : ∀ j, State j.val (fun a => Q a j.val) (m j) (b j) i.val (D j)
  body : ∀ j, (T j).J = j.val
  left : ∀ j, Sides j.val (T j).A
  union : ∀ j, (T j).A ∪ (T j).B = verts j.val
  disjoint : ∀ j, Disjoint (T j).A (T j).B
  free_edges : ∀ j, (T j).R = free (D j) (fun a => Q a j.val) i
  reserve : ∀ j, (T j).Q = Q i j.val
  split : ∀ j v, ∑ c, (T j).tag c v = m j i v
  tested : ∀ j, (T j).Tested d (budget n ks i) (Pool.time (tau d) n ks i) s C ι X

namespace Frame

variable (h : Frame d n z s C ι L W X P ks i last Q D m b T)
include h

lemma size : (ks.get i : ℝ) ≤ decay i.val * d := by
  have hh := h.identity
  exact (fall h.schedule i).trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (show z ≤ d by omega)) (by unfold decay; positivity))

lemma upper : ks.get i ≤ d := by
  have hd : decay i.val ≤ 1 :=
    pow_le_one₀ (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  exact Nat.cast_le.mp (h.size.trans (mul_le_of_le_one_left (by positivity) hd))

lemma time : L4 d ^ 10 ≤ Pool.time (tau d) n ks i ∧
    Pool.time (tau d) n ks i ≤ 2 * budget n ks i := by
  have hh := Pool.target_bounds (Pool.schedule_drop h.schedule i.val)
    (Pool.drop_nonempty i) h.large.tau.1 h.large.tau.2
  exact ⟨(Stage.minimum_bound d).trans ((le_mul_of_one_le_left
    (Nat.cast_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans hh.1),hh.2.2⟩

lemma positive : 0 < Pool.time (tau d) n ks i :=
  lt_of_lt_of_le (pow_pos h.large.pos _) h.time.1

lemma shape (j : ↥P) : (T j).Shape d := by
  refine ⟨?_,?_,h.disjoint j,?_,?_,?_,?_,(h.tested j).tags,?_⟩
  · rw [h.body]; exact h.left j
  · rw [h.body]; exact h.union j
  · rw [h.body,h.reserve]; exact h.pools.sub _ _ j.property
  · rw [h.body,h.free_edges]; exact fun _ _ he => (h.state j).sub he.1
  · rw [h.body]; exact h.family.expander _ j.property
  · rw [h.body]
    exact fun v => lt_of_le_of_lt (degree_le_of_le (h.family.sub _ j.property)) (h.bounded v)
  · rw [h.body, funext (h.split j)]
    exact (h.tags j).stages i

lemma degree (j : ↥P) (a : Bool) (v : V) :
    (((T j).links a).degree v : ℝ) ≤
      2 * scale (budget n ks i) (Pool.time (tau d) n ks i) a := by
  have hd := h.large
  have hu := (h.shape j).share_upper hd v
  rw [h.body] at hu
  cases a with
  | false =>
    change ((T j).R.degree v : ℝ) ≤ 2 * (2 * budget n ks i)
    rw [h.free_edges]
    have he := (abs_le.mp (estimate hd h.schedule h.pools j.property (h.tags j) (h.state j) v)).2
    have hh : (ks.get i:ℝ) ≤ budget n ks i := by
      apply Nat.cast_le.mpr
      rw [budget, List.drop_eq_getElem_cons i.isLt, List.sum_cons, List.get_eq_getElem]
      omega
    have ht := hd.tau
    have hs : 2 * (1 - tau d) * ks.get i * share d j.val v ≤ 2 * budget n ks i :=
      (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num)
        (sub_nonneg.mpr ht.2)) (Nat.cast_nonneg _)) hu).trans
        (mul_le_mul (mul_le_of_le_one_right (by norm_num) (sub_le_self 1 ht.1))
          hh (by positivity) (by norm_num))
    have hr := Real.rpow_le_one_of_one_le_of_nonpos hd.one
      (by norm_num : -(3:ℝ)/4 ≤ 0)
    linarith only [he, hs, mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (budget n ks i))]
  | true =>
    change ((T j).Q.degree v : ℝ) ≤ 2 * Pool.time (tau d) n ks i
    rw [h.reserve]
    by_cases hv : v ∈ verts j.val
    · refine (h.pools.degree i _ j.property v hv).2.trans ?_
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by
        linarith only [hu, one_div_le_one_div_of_le zero_lt_one hd.one]) h.positive.le
    · have h0 := Nat.eq_zero_of_le_zero ((degree_le_of_le (v := v)
        (h.pools.sub i _ j.property)).trans (degree_out hv).le)
      rw [h0,Nat.cast_zero]
      exact mul_nonneg (by norm_num) h.positive.le

lemma inputs (hC : 1 ≤ C) (hD : C ≤ L2 d) (hs : 0 < s)
    (he : 10*C * rate d i.val s ≤ 1 / 100000) (hi : ι ≤ 1 / 1000) :
    Inputs T d (budget n ks i) (Pool.time (tau d) n ks i) (rate d i.val s) (10*C) ι X := by
  refine ⟨h.large,?_,?_,?_,by linarith only [hC],?_,he,hi⟩
  · intro j
    have hc : Costs d i.val (ks.get i) s C := ⟨h.large,hC,hD,hs,h.size⟩
    refine (h.tested j).data hc (h.shape j) (cost_lower h.schedule i)
      h.upper h.positive ?_ (h.degree j)
    rw [h.body,h.reserve]
    exact h.pools.degree i _ j.property
  · intro v
    refine le_trans (Nat.cast_le.mpr ?_) (h.family.overlap h.large.regular h.bounded v)
    refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ he => Subtype.ext he)
    intro j hj
    have hh := (mem_filter.mp hj).2
    rw [h.body] at hh
    exact mem_filter.mpr ⟨j.property, hh⟩
  · intro v
    have hh := (h.family.mass_bound h.large.regular h.bounded v).2
    rw [mass, ← sum_attach P] at hh
    simp_rw [h.body]
    exact hh
  · exact le_add_of_nonneg_left (by unfold decay; positivity)

lemma tests {A : Type*} {μ : A → V → ℝ} (hd : Transfer.Large r d)
    (hr : Transfer.Receiver G H M X) (hu : Protect.Intervals μ d r U) :
    Tests T M (budget n ks i) (Pool.time (tau d) n ks i) d r U := by
  refine ⟨hd,hr.matching,hu.size,hu.overlap,?_,h.degree⟩
  rintro (_|_)
  · exact h.time.1.trans h.time.2
  · exact h.time.1

lemma ready (hl : L ≤ G) (hr : Transfer.Receiver G H M X)
    (hm : ∀ j u v, (D j).Adj u v → ¬M.Adj u v) : Ready T G H M X := by
  refine ⟨hr,?_,?_⟩
  · intro j
    rw [h.reserve]
    exact (h.pools.sub _ _ j.property).trans ((h.family.sub _ j.property).trans hl)
  · intro j u v he
    rw [h.reserve] at he
    exact hm j _ _ ((h.state j).pools i (by simp [pending]) he)

end Frame
end LinearArboricity.Payment
