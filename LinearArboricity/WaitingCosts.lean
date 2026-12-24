import LinearArboricity.PoolTimes

/-! Suffix sums with the original stage indices. -/

open Finset
open scoped Classical

namespace LinearArboricity.Waiting

open Stage Pool

variable {m q r : ℕ} {ks : List ℕ} {s : ℝ}

def waiting (i : Fin ks.length) := univ.filter (fun j => i ≤ j)

def budget (r : ℕ) (ks : List ℕ) (i : Fin ks.length) := (ks.drop i.val).sum + r

lemma sum_waiting {M : Type*} [AddCommMonoid M] (i : Fin ks.length) (f : List ℕ → M) :
    ∑ j ∈ waiting i, f (ks.drop j.val) =
      ∑ j ∈ range (ks.drop i.val).length, f ((ks.drop i.val).drop j) := by
  refine sum_bij (fun j _ => j.val - i.val) ?_ ?_ ?_ ?_
  · intro j hj
    have hh : i.val ≤ j.val := (mem_filter.mp hj).2
    rw [mem_range, List.length_drop]
    dsimp only
    omega
  · intro a ha b hb he
    have h1 : i.val ≤ a.val := (mem_filter.mp ha).2
    have h2 : i.val ≤ b.val := (mem_filter.mp hb).2
    dsimp only at he
    exact Fin.ext (by omega)
  · intro j hj
    rw [mem_range, List.length_drop] at hj
    refine ⟨⟨j + i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · exact Nat.le_add_left _ _
    · exact Nat.add_sub_cancel _ _
  · intro j hj
    have hh : i.val ≤ j.val := (mem_filter.mp hj).2
    rw [List.drop_drop, Nat.add_sub_of_le hh]

lemma sum_heads (ks : List ℕ) :
    ∑ i ∈ range ks.length, (ks.drop i).headD 0 = ks.sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.length_cons, sum_range_succ']
    simp only [List.drop_succ_cons, List.drop_zero, List.headD_cons, List.sum_cons]
    rw [ih, add_comm]

lemma waiting_cost (i : Fin ks.length) :
    ∑ j ∈ waiting i, ks.get j = (ks.drop i.val).sum := by
  rw [← sum_heads, ← sum_waiting i (fun L => L.headD 0)]
  refine sum_congr rfl fun j _ => ?_
  rw [List.drop_eq_getElem_cons j.isLt]
  rfl

lemma waiting_time (s : ℝ) (r : ℕ) (i : Fin ks.length) :
    ∑ j ∈ waiting i, time s r ks j =
      2 * (budget r ks i : ℝ) - 2 * (1-s) * ks.get i := by
  unfold time budget
  rw [sum_waiting, List.drop_eq_getElem_cons i.isLt, suffix_sum, List.sum_cons, List.get_eq_getElem]
  push_cast
  ring

lemma cost_lower (h : Schedule m q ks r) (i : Fin ks.length) : m ≤ ks.get i := by
  have hh := schedule_drop h i.val
  rw [List.drop_eq_getElem_cons i.isLt] at hh
  cases hh with
  | step hk _ => exact hk.minimum

lemma error_budget (h : Schedule m q ks r) (i : Fin ks.length) :
    ((waiting i).card + 1) * m ≤ budget r ks i := by
  have hh : (waiting i).card * m ≤ (ks.drop i.val).sum := by
    rw [← waiting_cost]
    simpa using sum_le_sum (s := waiting i) fun j _ => cost_lower h j
  have hr := h.remainder.1
  unfold budget
  rw [add_mul, one_mul]
  omega

end LinearArboricity.Waiting
