import LinearArboricity.FullProbMoment

/-! The expectation rules needed for Lemmas 3.4 and 3.5. Outcomes
need not form a finite space. A function registered at A is integrable
and depends on the inputs in A. Products are used only for disjoint
inputs or when one factor is bounded between zero and one. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.FullProb

open LocalLemma Sampling

structure Inputs (Ω J : Type*) where
  E : (Ω → ℝ) → ℝ
  rv : Finset J → (Ω → ℝ) → Prop
  const (A) (c : ℝ) : rv A (fun _ => c)
  widen {A B f} : A ⊆ B → rv A f → rv B f
  add {A f g} : rv A f → rv A g → rv A (fun x => f x + g x)
  scale {A f} (c : ℝ) : rv A f → rv A (fun x => c*f x)
  part {A f} : rv A f → rv A (fun x => max (f x) 0)
  event {A f} (s : ℝ) : rv A f → rv A (fun x => if s ≤ f x then 1 else 0)
  exponential {A f} : rv A f → (∃ t, ∀ x, f x ≤ t) → rv A (fun x => exp (f x))
  mul {A f g} : rv A f → rv A g → (∀ x, 0 ≤ g x ∧ g x ≤ 1) → rv A (fun x => f x*g x)
  norm (c : ℝ) : E (fun _ => c) = c
  linear {A f g} : rv A f → rv A g → E (fun x => f x + g x) = E f + E g
  scalar {A f} (c : ℝ) : rv A f → E (fun x => c * f x) = c * E f
  mono {A f g} : rv A f → rv A g → (∀ x, f x ≤ g x) → E f ≤ E g
  factor {A B f g} : Disjoint A B → rv A f → rv B g →
    rv (A ∪ B) (fun x => f x * g x) ∧ E (fun x => f x * g x) = E f * E g

namespace Inputs

variable {Ω J ι : Type*} (P : Inputs Ω J) {A : Finset J} {f g : Ω → ℝ}

noncomputable def prob (q : Ω → Prop) : ℝ := P.E (fun x => if q x then 1 else 0)

lemma sub (hf : P.rv A f) (hg : P.rv A g) : P.rv A (fun x => f x-g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using P.add hf (P.scale (-1) hg)

lemma subtract (hf : P.rv A f) (hg : P.rv A g) :
    P.E (fun x => f x-g x) = P.E f-P.E g := by
  have h := P.linear hf (P.scale (-1) hg)
  rw [P.scalar _ hg] at h
  simpa only [neg_one_mul,sub_eq_add_neg] using h

lemma absolute (hf : P.rv A f) : P.rv A (fun x => |f x|) := by
  have he (x : Ω) : |f x| = max (f x) 0 + max (-1*f x) 0 := by
    rcases le_total 0 (f x) with h|h
    · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h]
    · simp [max_eq_right h,max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h]
  simp_rw [he]
  exact P.add (P.part hf) (P.part (P.scale (-1) hf))

lemma nonneg (hf : P.rv A f) (h : ∀ x, 0 ≤ f x) : 0 ≤ P.E f :=
  (P.norm 0).symm.le.trans (P.mono (P.const A 0) hf h)

lemma add_up {s : Finset ι} {X : ι → Ω → ℝ} (h : ∀ i ∈ s, P.rv A (X i)) :
    P.rv A (fun x => ∑ i ∈ s, X i x) ∧
      P.E (fun x => ∑ i ∈ s, X i x) = ∑ i ∈ s, P.E (X i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using And.intro (P.const A 0) (P.norm 0)
  | @insert i s hi ih =>
    obtain ⟨hr,he⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    have hh := h i (mem_insert_self _ _)
    simp only [sum_insert hi]
    exact ⟨P.add hh hr,(P.linear hh hr).trans (congrArg (P.E (X i) + ·) he)⟩

lemma product {s : Finset J} {X : J → Ω → ℝ} (h : ∀ i, P.rv {i} (X i)) :
    P.rv s (fun x => ∏ i ∈ s, X i x) ∧
      P.E (fun x => ∏ i ∈ s, X i x) = ∏ i ∈ s, P.E (X i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using And.intro (P.const ∅ 1) (P.norm 1)
  | @insert i s hi ih =>
    have hh := P.factor (disjoint_singleton_left.mpr hi) (h i) ih.1
    simpa only [singleton_union,prod_insert hi,ih.2] using hh

end Inputs
end LinearArboricity.FullProb
