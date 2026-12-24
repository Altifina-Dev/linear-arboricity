import LinearArboricity.WaitingHalving
import LinearArboricity.Signs

/-! Parity for the terminal splitting graph without free leaves. In a
closed component, every real edge contributes two positions and every
hub edge contributes one. Half the hub edges have negative factor. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal
open Signs

variable {V E : Type*} {g : Ends E V} {c : Ends E Bool}
    {S : Finset E} {U : Finset V} {x : V}

noncomputable def positions (g : Ends E V) (U : Finset V) (e : E) :=
  ∑ y ∈ U, inc g e y

noncomputable def tagsAt (g : Ends E V) (c : Ends E Bool) (S : Finset E)
    (U : Finset V) (a : ℤ) := S.filter (fun e => positions g U e = 1 ∧ factor c e = a)

structure Closed (g : Ends E V) (c : Ends E Bool) (S : Finset E) (U : Finset V) : Prop where
  edges : ∀ e ∈ S, positions g U e = 1 ∨ (positions g U e = 2 ∧ factor c e = -1)
  sides : (tagsAt g c S U (-1)).card = (tagsAt g c S U 1).card

lemma Closed.count (h : Closed g c S U) :
    ∑ y ∈ U, degree g S y = 2 * (S.filter fun e => factor c e = -1).card := by
  have he (e) (he : e ∈ S) :
      positions g U e + (if positions g U e = 1 ∧ factor c e = -1 then 1 else 0) =
      2 * (if factor c e = -1 then 1 else 0) +
        (if positions g U e = 1 ∧ factor c e = 1 then 1 else 0) := by
    rcases h.edges e he with he | ⟨he,hf⟩
    · have hh := factor_cases c {e}
      rw [prod_singleton] at hh
      rcases hh with hh | hh <;> norm_num [he,hh]
    · norm_num [he,hf]
  have hh := sum_congr (s₁ := S) rfl he
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_filter, ← sum_filter,
    ← sum_filter] at hh
  simp only [sum_const, smul_eq_mul, mul_one] at hh
  have hu := h.sides
  unfold tagsAt at hu
  rw [hu] at hh
  unfold degree
  rw [sum_comm]
  exact Nat.add_right_cancel hh

lemma Closed.parity (h : Closed g c S U) :
    ∏ e ∈ S, factor c e = (-1 : ℤ) ^ ((∑ y ∈ U, degree g S y)/2) := by
  have he (e) : factor c e = if factor c e = -1 then -1 else 1 := by
    have hh := factor_cases c {e}
    rw [prod_singleton] at hh
    rcases hh with hh | hh <;> norm_num [hh]
  rw [h.count, Nat.mul_div_cancel_left _ (by decide : 0 < 2), ← prod_const]
  exact (prod_congr rfl fun e _ => he e).trans (prod_filter _ _).symm

lemma Closed.balanced (h : Closed g c S U) (hc : ConnectedAt g S x) (he : EvenAt g S)
    (hu : 4 ∣ ∑ y ∈ U, degree g S y) :
    ∃ f : E → Bool, ∀ y, ∑ e ∈ S, contribution g c y e (f e) = 0 := by
  obtain ⟨n,hn⟩ := hu
  have hp : ∏ e ∈ S, factor c e = 1 := by
    rw [h.parity, hn, show 4*n/2 = 2*n by omega, pow_mul]
    norm_num
  obtain ⟨p,cs,hplan,hh⟩ := even_signs hc he c
  obtain ⟨f,_,hf⟩ := hh true (fun _ => true)
  exact ⟨f, fun y => by simpa [hp] using hf y⟩

lemma Closed.halve (h : Closed g c S U) (hc : ConnectedAt g S x) (he : EvenAt g S)
    (hu : ∀ y ∈ U, 4 ∣ degree g S y) :
    ∃ f : E → Bool, ∀ y, ∑ e ∈ S, contribution g c y e (f e) = 0 :=
  h.balanced hc he (dvd_sum hu)

end LinearArboricity.Terminal
