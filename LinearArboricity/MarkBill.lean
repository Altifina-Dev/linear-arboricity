import LinearArboricity.SignDecision

/-! Separate the cost of the loop at each hub from the total
number of marks. This retains a valid bound even if a loop and
a mark cancel at the same hub. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open Signs

universe u v w z

variable {E : Type u} {V : Type v} {J : Type w} {I : Type z}
    {S : Finset E} {g : Ends E V} {c : Ends E Bool}
    {m : ℕ} {hub : V → Option J} {name : E → I}

def MarkBill (g : Ends E V) (c : Ends E Bool) (S : Finset E) (hub : V → Option J)
    (P : V → Prop) (m : ℕ) {I : Type z} (name : E → I) (bit : E → Bool) :=
  ∀ x j, ∀ T : Finset E, (∀ e ∈ S, ∀ b, hub (g e b) = some j → e ∈ T) →
    ∀ U : Finset V, (∀ v, hub v = some j ↔ v ∈ U) →
      ∃ f : V → ℤ, (∀ v, 0 ≤ f v) ∧
        ∑ v ∈ U, f v ≤ 2 * (⌈((T.card:ℝ) + U.card) / m⌉₊ : ℤ) ∧
        ∀ v, |∑ e ∈ S, contribution g c v e (readBit name bit x e)| ≤
          f v + (if P v then 2 else 0)

theorem decide_costs [Fintype J] [Fintype V] (he : EvenAt g S) (c : Ends E Bool)
    (hub : V → Option J) (P : V → Prop) (hm : 0 < m)
    (hp : ∀ T ∈ components g S, ∃ x, Incident g T x ∧ P x) :
    ∃ (name : E → Signed (E ⊕ V)), ∃ bit, Decision g c S hub P m name bit ∧ MarkBill g c S hub P m name bit := by
  obtain ⟨B,hB,L,hL⟩ := close_all he c P hp
  obtain ⟨C,n,t,h⟩ := signal_choice hL hub hm
  let i : E ↪ E ⊕ V := ⟨Sum.inl,Sum.inl_injective⟩
  have hh : Influence g S hub m (n ∘ i) := h.control.pull i id
    (by intro e he; exact inl_mem_disjSum.mpr he) (by intros; rfl) (by intros; rfl)
  let a := fun x v => ∑ e ∈ S, contribution g c v e (readBit (n ∘ i) (t ∘ i) x e)
  let b := fun x v => ∑ e ∈ S.disjSum B, contribution (loops g) (both V c) v e (readBit n t x e)
  have heq (x v) : b x v = a x v + if v ∈ B then
      2 * value (readBit n t x (.inr v)) else 0 := loop_contribution c g v B (readBit n t x) S
  refine ⟨_,t ∘ i,⟨hh,?_,?_,?_⟩,?_⟩
  · intro u hu e he f hf h'
    have hc : ∀ a ∈ S.disjSum B, u (loops g a false) = u (loops g a true) := by
      rintro (a|a) ha
      · exact hu a (inl_mem_disjSum.mp ha)
      · rfl
    exact h.group_id u hc _ (inl_mem_disjSum.mpr he) _ (inl_mem_disjSum.mpr hf) h'
  · intro x v hv hp'
    have hz : b x v = 0 := h.exact x v hv
    rw [heq,if_neg (fun hv' => hp' (hB v hv')),add_zero] at hz
    exact hz
  · intro x j T ht U hu
    have hc : ∀ e ∈ S.disjSum B, ∀ b, hub (loops g e b) = some j → e ∈ T.disjSum U := by
      rintro (e|v) he d hd
      · exact inl_mem_disjSum.mpr (ht e (inl_mem_disjSum.mp he) d hd)
      · exact inr_mem_disjSum.mpr ((hu v).mp hd)
    have hs := h.group x j _ hc U (fun v => (hu v).mpr)
    rw [card_disjSum,Nat.cast_add] at hs
    have hi (v : V) : |a x v| ≤ |b x v| + (if P v then 2 else 0) := by
      rw [heq]
      simp only [abs_eq_max_neg]
      by_cases hv : v ∈ B
      · rw [if_pos hv,if_pos (hB v hv)]
        cases hh : readBit n t x (.inr v) <;> unfold value <;> simp only [Bool.false_eq_true,
          ↓reduceIte] <;> omega
      · rw [if_neg hv,add_zero]
        split <;> omega
    apply (sum_le_sum (s := U) (fun v _ => hi v)).trans
    rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_comm _ (2 : ℤ),mul_add]
    exact add_le_add hs le_rfl

  · intro x j T ht U hu
    have hc : ∀ e ∈ S.disjSum B, ∀ b, hub (loops g e b) = some j → e ∈ T.disjSum U := by
      rintro (e|v) he d hd
      · exact inl_mem_disjSum.mpr (ht e (inl_mem_disjSum.mp he) d hd)
      · exact inr_mem_disjSum.mpr ((hu v).mp hd)
    have hs := h.group x j _ hc U (fun v => (hu v).mpr)
    rw [card_disjSum,Nat.cast_add] at hs
    have hi (v : V) : |a x v| ≤ |b x v| + (if P v then 2 else 0) := by
      rw [heq]
      simp only [abs_eq_max_neg]
      by_cases hv : v ∈ B
      · rw [if_pos hv,if_pos (hB v hv)]
        cases hh : readBit n t x (.inr v) <;> unfold value <;> simp only [Bool.false_eq_true,
          ↓reduceIte] <;> omega
      · rw [if_neg hv,add_zero]
        split <;> omega
    exact ⟨fun v => |b x v|,fun _ => abs_nonneg _,hs,hi⟩

end LinearArboricity.Fragments
