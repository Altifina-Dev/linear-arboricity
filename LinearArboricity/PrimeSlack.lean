import LinearArboricity.Vacancies
import LinearArboricity.Signs

/-!
For a system of paired positions with variable capacities,
a balanced split exists if every nontrivial component has a
vacancy. Join all vacant positions to one unconstrained vertex.
-/

open Finset
open scoped Classical

namespace LinearArboricity.Payment.Prime.Slack

open Signs

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    {g : Ends E V} {k : V → ℕ}

abbrev Vacant (g : Ends E V) (k : V → ℕ) := Σ x : V, Fin (2*k x - degree g univ x)

abbrev Filled (g : Ends E V) (k : V → ℕ) := E ⊕ Vacant g k

def ends (g : Ends E V) (k : V → ℕ) : Ends (Filled g k) (Option V)
  | .inl e, b => some (g e b)
  | .inr p, false => some p.1
  | .inr _, true => none

omit [Fintype V] in
theorem inc_ends (e : E) (x : V) :
    inc (ends g k) (.inl e) (some x) = inc g e x := by simp [inc,ends]

omit [Fintype V] in
theorem inc_hole (p : Vacant g k) (x : V) :
    inc (ends g k) (.inr p) (some x) = if p.1 = x then 1 else 0 := by
  simp [inc,ends]

theorem count (g : Ends E V) (k : V → ℕ) (x : V) :
    (∑ p : Vacant g k, if p.1 = x then 1 else 0) = 2*k x - degree g univ x := by
  rw [Fintype.sum_sigma,sum_eq_single x]
  · simp
  · intro y _ h
    simp [h]
  · simp

theorem capacity (hd : ∀ x, degree g univ x ≤ 2*k x) (x : V) :
    degree (ends g k) univ (some x) = 2*k x := by
  rw [degree,Fintype.sum_sum_type]
  simp only [inc_ends,inc_hole,count]
  exact Nat.add_sub_of_le (hd x)

def Available (g : Ends E V) (k : V → ℕ) :=
  ∀ W : Finset V, (∀ e b, g e b ∈ W → g e (!b) ∈ W) →
    (∀ x ∈ W, degree g univ x = 2*k x) → ∀ e b, g e b ∉ W

lemma connected (hd : ∀ x, degree g univ x ≤ 2*k x) (ha : Available g k) :
    ConnectedAt (ends g k) univ none := by
  intro T ht hc
  let W := univ.filter (fun v => some v ∉ T)
  have he (v) : v ∈ W ↔ some v ∉ T := by simp [W]
  have hw (e : E) (b : Bool) (hb : g e b ∈ W) : g e (!b) ∈ W := by
    refine (he _).mpr (fun h => (he _).mp hb ?_)
    have hh := hc (.inl e) (mem_univ _) (!b) h
    simpa [ends] using hh
  have hh (p : Vacant g k) : some p.1 ∈ T := hc (.inr p) (mem_univ _) true ht
  have hf (x) (hx : x ∈ W) : degree g univ x = 2*k x := by
    by_contra hn
    have := hd x
    exact (he _).mp hx (hh ⟨x,⟨0,by omega⟩⟩)
  rintro (e|p) _ b
  · exact Classical.byContradiction fun h => ha W hw hf e b ((he _).mpr h)
  · cases b
    · exact hh p
    · exact ht

omit [Fintype V] in
lemma half (x : V) (f : E → Bool) (n : ℕ) (hd : degree g univ x = 2*n)
    (hs : ∑ e, contribution g (fun _ _ => true) x e (f e) = 0) (i : Bool) :
    ∑ e, (if f e = i then inc g e x else 0) = n := by
  have ht (e : E) : contribution g (fun _ _ => true) x e (f e) =
      value i * (2*(if f e = i then (inc g e x : ℤ) else 0) - inc g e x) := by
    cases i <;> cases hf : f e <;> by_cases he : g e false = x <;>
      by_cases he' : g e true = x <;> norm_num [contribution,inc,he,he',value]
  have hu : value i ≠ 0 := by cases i <;> decide
  simp_rw [ht,← mul_sum,sum_sub_distrib,← mul_sum] at hs
  have hv := sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left hu)
  have hz : 2 * ∑ e, (if f e = i then inc g e x else 0) = degree g univ x := by
    unfold degree
    exact_mod_cast hv
  omega

lemma divide (hd : ∀ x, degree g univ x ≤ 2*k x) (ha : Available g k) :
    ∃ f : E → Bool, ∀ x i, ∑ e, (if f e = i then inc g e x else 0) ≤ k x := by
  obtain ⟨_,_,_,hc⟩ := free_signs (P := fun y => y = none) (connected hd ha) rfl
    (by rintro (_|x) hx; exact (hx rfl).elim; exact ⟨_,capacity hd x⟩) (fun _ _ => true)
  obtain ⟨f,_,hf⟩ := hc true (fun _ => true)
  refine ⟨fun e => f (.inl e),fun x i => ?_⟩
  have hh := half (some x) f (k x) (capacity hd x) (hf (some x) (by simp)) i
  rw [Fintype.sum_sum_type] at hh
  simp only [inc_ends] at hh
  exact le_trans (Nat.le_add_right _ _) hh.le

end LinearArboricity.Payment.Prime.Slack
