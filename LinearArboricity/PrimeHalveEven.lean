import LinearArboricity.PrimeHalveGraph

/-! The free vertex also has even degree. The sum of the degrees
over a whole sheet counts each edge in that sheet twice. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.Project.Level
open Signs Splitting Links Fragments

universe u

variable {V I J W : Type u} [Fintype V] [Fintype I] [Fintype W] [Fintype J]
    {D : Input (W × V) I (J × W)} {L : W → SimpleGraph V} {T : Finset (W × V)} {p : W × V → W × V → Bool}
    {c k d : ℕ}

omit [Fintype W] in
lemma last_even {E X : Type*} [Fintype X] {g : Ends E X} {S : Finset E}
    {a : X → W} {v : X} (hh : ∀ e, a (g e false) = a (g e true))
    (h : ∀ x, a x = a v → x ≠ v → 2 ∣ degree g S x) : 2 ∣ degree g S v := by
  let R := univ.filter fun x => a x = a v
  have hv : v ∈ R := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have he : 2 ∣ ∑ x ∈ R, degree g S x := by
    unfold Signs.degree
    rw [sum_comm]
    refine dvd_sum fun e _ => ?_
    unfold inc
    rw [sum_add_distrib]
    simp only [sum_ite_eq, R,mem_filter,mem_univ,true_and,hh]
    split <;> decide
  have hu : 2 ∣ ∑ x ∈ R.erase v, degree g S x :=
    dvd_sum fun x hx => h _ (mem_filter.mp (mem_erase.mp hx).2).2 (mem_erase.mp hx).1
  rw [← sum_erase_add _ _ hv,Nat.dvd_add_right hu] at he
  exact he

omit [Fintype W] [Fintype V] in
lemma quota_four (hc : 4 ∣ c) (a : (W × V) × Bool) : 4 ∣ quota T c a := by
  unfold quota
  split
  · exact hc
  · split <;> omega

lemma even (h : Within D (sheets L) T p c) (hc : 4 ∣ c)
    (hs : ∀ i u, D.node i = some u → u.2 = (D.place i).1.1)
    (hb : ∀ u, ∑ i ∈ atHub D.node u, value (D.side i) = 0) :
    EvenAt (ends D L T p c) univ := by
  have hh (v) (hv : ¬free v) : 2 ∣ degree (ends D L T p c) univ v := by
    rcases v with a|u|w
    · rw [at_slot h]
      exact dvd_trans (by decide : 2 ∣ 4) (quota_four hc _)
    · apply even_hub (c := polarity D L T p c) (s := fun _ => true)
      rw [at_hub]
      simpa [value] using hb u
    · exact (hv rfl).elim
  intro v
  by_cases hv : free v
  · apply last_even (a := group) (group_eq hs)
    intro x hx hn
    refine hh x fun h' => hn ?_
    rcases v with a|u|w <;> rcases x with b|t|i <;>
      simp [free,hub,group] at hv h' hx ⊢
    exact hx
  · exact hh _ hv

end LinearArboricity.Terminal.Project.Level
