import LinearArboricity.WaitingPrepared

/-! Pairing positive ends with negative ends. We count the two darts
of a loop separately. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs

variable {V E D : Type*} {g : Ends E V} {c : Ends E Bool}
    {S : Finset E} {u v : V} {s : E → Bool}

noncomputable def endsAt (g : Ends E V) (S : Finset E) (v : V) :=
  (S ×ˢ (univ : Finset Bool)).filter fun a => tail g a = v

def positive (c : Ends E Bool) (s : E → Bool) (a : Dart E) := c a.1 a.2 = s a.1

lemma count_ends (g : Ends E V) (S : Finset E) (v : V) :
    (endsAt g S v).card = degree g S v := by
  rw [endsAt,card_filter,sum_product]
  unfold degree
  exact sum_congr rfl fun e _ => by simp only [inc,tail,Fintype.sum_bool,add_comm]

lemma end_sum (g : Ends E V) (c : Ends E Bool) (S : Finset E) (s : E → Bool) (v : V) :
    ∑ a ∈ endsAt g S v, (if positive c s a then (1:ℤ) else -1) =
      ∑ e ∈ S, contribution g c v e (s e) := by
  rw [endsAt,sum_filter,sum_product]
  refine sum_congr rfl fun e _ => ?_
  have hh (d : Dart E) : (if positive c s d then (1:ℤ) else -1) =
      value (c d.1 d.2) * value (s d.1) := by
    by_cases h : positive c s d
    · rw [if_pos h,show c d.1 d.2 = s d.1 from h]
      cases s d.1 <;> decide
    · rw [if_neg h]
      unfold positive at h
      cases ha : c d.1 d.2 <;> cases hb : s d.1 <;> simp [value,ha,hb] at *
  simp only [Fintype.sum_bool,tail,contribution,hh,add_comm]

lemma halves (X : Finset D) (p : D → Prop)
    (h : ∑ d ∈ X, (if p d then (1:ℤ) else -1) = 0) :
    (X.filter p).card = (X.filter fun d => ¬ p d).card := by
  have he (d : D) : (if p d then (1:ℤ) else -1) =
      (if p d then 1 else 0) - (if ¬ p d then 1 else 0) := by
    by_cases h : p d <;> simp [h]
  simp_rw [he] at h
  rw [sum_sub_distrib,← sum_filter,← sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one,sub_eq_zero] at h
  exact_mod_cast h

structure Twins (V D : Type*) where
  left : V → Finset D
  right : V → Finset D
  disjoint : ∀ v, Disjoint (left v) (right v)
  matchTo : ∀ v, ↥(left v) ≃ ↥(right v)

noncomputable def from_signs (g : Ends E V) (c : Ends E Bool) (S : Finset E)
    (s : E → Bool) (hub : V → Prop)
    (h : ∀ v, hub v → ∑ e ∈ S, contribution g c v e (s e) = 0) : Twins V (Dart E) := by
  let X v := if hub v then endsAt g S v else ∅
  refine ⟨fun v => (X v).filter (positive c s),
    fun v => (X v).filter fun d => ¬ positive c s d,?_,?_⟩
  · intro v
    exact disjoint_left.mpr fun _ hl hr => (mem_filter.mp hr).2 (mem_filter.mp hl).2
  · intro v
    apply Fintype.equivOfCardEq
    rw [Fintype.card_coe,Fintype.card_coe]
    apply halves
    unfold X
    split
    · exact (end_sum _ _ _ _ _).trans (h v (by assumption))
    · simp

lemma count_left (hub : V → Prop) (h : ∀ v, hub v → ∑ e ∈ S, contribution g c v e (s e) = 0)
    (hv : hub v) : 2*((from_signs g c S s hub h).left v).card = degree g S v := by
  let W := from_signs g c S s hub h
  have he : (W.left v).card = (W.right v).card := by
    simpa using Fintype.card_congr (W.matchTo v)
  change 2*(W.left v).card = _
  rw [two_mul,← count_ends]
  have hu : W.left v ∪ W.right v = endsAt g S v := by
    ext d
    simp [W,from_signs,hv]
    tauto
  have hh := (card_union_of_disjoint (W.disjoint v)).symm.trans (congrArg card hu)
  omega

end LinearArboricity.Terminal.Links
