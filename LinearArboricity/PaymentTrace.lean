import LinearArboricity.PaymentConsume

/-! Accounting for side differences in §10.1. At an oriented
split a body can have two hubs. At either hub the set-aside tags
contribute with one sign only. The new errors have opposite signs
in the two children. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ} {C z m a b D n : ℝ} {S : Finset I}

structure HubSplit (a b z m D : ℝ) : Prop where
  split : ∃ l r e : Bool → ℝ,
    (∀ i, 0 ≤ l i * r i) ∧ (∑ i, |l i + r i|) ≤ a ∧
    (∑ i, |e i|) ≤ m + D ∧ b ≤ (∑ i, |l i + e i|) ∧ z ≤ (∑ i, |r i - e i|)

lemma HubSplit.spread (h : HubSplit a b z m D) :
    b ≤ a + (m + D) ∧ z ≤ a + (m + D) ∧ b + z ≤ a + 2 * (m + D) := by
  obtain ⟨l,r,e,hl,ha,he,hb,hz⟩ := h.split
  have hh (i : Bool) : |l i + r i| = |l i| + |r i| := by
    rcases le_total (l i) 0 with h | h
    · rcases h.eq_or_lt with h | h
      · simp [h]
      have hr : r i ≤ 0 := not_lt.mp fun he => (mul_neg_of_neg_of_pos h he).not_ge (hl i)
      rw [abs_of_nonpos (add_nonpos h.le hr),abs_of_nonpos h.le,abs_of_nonpos hr,neg_add]
    · rcases h.eq_or_lt with h | h
      · simp [← h]
      have hr : 0 ≤ r i := not_lt.mp fun he => (mul_neg_of_pos_of_neg h he).not_ge (hl i)
      rw [abs_of_nonneg (add_nonneg h.le hr),abs_of_nonneg h.le,abs_of_nonneg hr]
  simp_rw [hh] at ha
  have hx := hb.trans (sum_le_sum (s := univ) (fun i _ => abs_add_le (l i) (e i)))
  have hy := hz.trans (sum_le_sum (s := univ) (fun i _ => abs_sub (r i) (e i)))
  rw [sum_add_distrib] at ha hx hy
  have hL : 0 ≤ ∑ i, |l i| := sum_nonneg fun _ _ => abs_nonneg _
  have hR : 0 ≤ ∑ i, |r i| := sum_nonneg fun _ _ => abs_nonneg _
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The signed side differences on the groups at the terminal
cost, indexed by the leaves of the preceding halving history. -/
inductive Trace (f : I → ℝ) : Finset I → ℝ → ℕ → ℝ → ℝ → Prop where
  | leaf {a : ℝ} (i : I) (h : |f i| ≤ a) : Trace f {i} a 0 0 0
  | step {A B : Finset I} {a b z m D m₁ m₂ D₁ D₂ : ℝ} {n : ℕ}
      (hl : Trace f A b n m₁ D₁) (hr : Trace f B z n m₂ D₂)
      (hs : Disjoint A B) (h : HubSplit a b z m D) (hm : 0 ≤ m) (hd : D ≤ 2) :
      Trace f (A ∪ B) a (n+1) (m + m₁ + m₂) (D + D₁ + D₂)

namespace Trace

variable {f : I → ℝ} {l : ℕ}

omit [Fintype I] in
lemma total (h : Trace f S a l m D) :
    ∑ i ∈ S, |f i| ≤ a + 2 * (m + D) := by
  induction h with
  | leaf i h => simpa using h
  | step _ _ hs h _ _ hl hr =>
    rw [sum_union hs]
    linarith only [hl,hr,h.spread.2.2]

omit [Fintype I] in
lemma branch (h : Trace f S a l m D) (i : I) (hi : i ∈ S) : |f i| ≤ a + m + 2*l := by
  suffices hh : 0 ≤ m ∧ ∀ i ∈ S, |f i| ≤ a + m + 2*l from hh.2 i hi
  clear hi
  induction h with
  | leaf i h => simpa using h
  | step _ _ _ h hm hd hl hr =>
    refine ⟨add_nonneg (add_nonneg hm hl.1) hr.1, ?_⟩
    intro i hi
    rw [Nat.cast_add,Nat.cast_one]
    rcases mem_union.mp hi with hi | hi
    · linarith only [hd,hl.2 _ hi,hr.1,h.spread.1]
    · linarith only [hd,hr.2 _ hi,hl.1,h.spread.2.1]

end Trace

noncomputable def decay (i : ℕ) := ((3:ℝ) / 4) ^ i

noncomputable def rate (d i : ℕ) (s : ℝ) := decay i / s + 1 / log d ^ 3

noncomputable def baseMass (d : ℕ) (J : SimpleGraph V) :=
  max 1 (weight d J / d)

namespace Task

structure Charges (T : Task V k) (d : ℕ) (s C : ℝ) : Prop where
  history : ∃ (g l : ℕ) (f : Fin g → ℝ) (leaf : Fin k → Fin g) (m D : ℝ),
    Trace f univ 0 l m D ∧ (l:ℝ) ≤ C * log d ∧ m ≤ C * log d * baseMass d T.J ∧
    (T.Small d →
      D ≤ C * (k * weight d T.J / (d * s) + 1) ∧
      (∀ c, (T.cost c : ℝ) ≤ |f (leaf c)| + C * log d * baseMass d T.J) ∧
      (∑ c, (T.cost c : ℝ)) ≤ ∑ j, |f j| + C * log d * baseMass d T.J +
        2 / L2 d ^ 20 * weight d T.J) ∧
    (¬T.Small d →
      D ≤ C * k ∧ (∑ c, (T.cost c : ℝ)) ≤ ∑ j, |f j| +
        C * k * (verts T.J).card * (d:ℝ) ^ (-(5:ℝ)/4))

end Task

end LinearArboricity.Payment
