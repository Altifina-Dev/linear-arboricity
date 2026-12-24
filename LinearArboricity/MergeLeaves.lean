import LinearArboricity.SignPlan

/-! Identify the free leaves at the starting vertex. Evenness at the
merged vertex follows by counting the two ends of each edge. -/

open Finset
open scoped Classical

namespace LinearArboricity.Signs

universe u v
variable {V : Type u} {E : Type v} {g : Ends E V} {c : Ends E Bool}
    {S : Finset E} {x y : V}

noncomputable def merge (P : V → Prop) (x : V) (g : Ends E V) : Ends E V :=
  fun e b => if P (g e b) then x else g e b

variable {P : V → Prop}

theorem merge_eq (hx : P x) (hy : ¬P y) (e : E) (b : Bool) :
    merge P x g e b = y ↔ g e b = y := by
  unfold merge
  split
  · next h => exact iff_of_false (fun h' => hy (h' ▸ hx)) (fun h' => hy (h' ▸ h))
  · rfl

theorem merge_contribution (hx : P x) (hy : ¬P y) (s : Bool) (e : E) :
    contribution (merge P x g) c y e s = contribution g c y e s := by
  simp only [contribution,merge_eq (g := g) hx hy]

theorem merge_degree (hx : P x) (hy : ¬P y) :
    degree (merge P x g) S y = degree g S y := by
  simp only [degree,inc,merge_eq (g := g) hx hy]

variable [Fintype V]

theorem handshake (g : Ends E V) (S : Finset E) :
    ∑ y, degree g S y = 2 * S.card := by
  unfold degree
  rw [sum_comm]
  simp [inc,sum_add_distrib,mul_comm]

theorem merge_even (hx : P x)
    (he : ∀ y, ¬P y → ∃ k, degree g S y = 2 * k) : EvenAt (merge P x g) S := by
  have hh (y) (hne : y ≠ x) : 2 ∣ degree (merge P x g) S y := by
    by_cases hy : P y
    · have hnot (e : E) (b : Bool) : merge P x g e b ≠ y := by
        unfold merge
        split
        · exact Ne.symm hne
        · next h => exact fun hh => h (hh.symm ▸ hy)
      simp [degree,inc,hnot]
    · rw [merge_degree hx hy]
      exact he y hy
  intro y
  by_cases hn : y = x
  · subst y
    have hs := handshake (merge P x g) S
    rw [← add_sum_erase _ _ (mem_univ x)] at hs
    have hsum : 2 ∣ ∑ y ∈ univ.erase x, degree (merge P x g) S y :=
      dvd_sum fun y hy => hh y (mem_erase.mp hy).1
    obtain ⟨k,hk⟩ := hsum
    exact ⟨S.card - k, by omega⟩
  · exact hh y hn

theorem merge_connected (hc : ConnectedAt g S x) :
    ConnectedAt (merge P x g) S x := by
  intro T ht hang e he b
  let f (z : V) := if P z then x else z
  let U := univ.filter fun z => f z ∈ T
  have hu : x ∈ U := mem_filter.mpr ⟨mem_univ _, by simp [f,ht]⟩
  have hh : ∀ a ∈ S, ∀ b, g a b ∈ U → g a (!b) ∈ U :=
    fun a ha b hb => mem_filter.mpr ⟨mem_univ _,hang a ha b (mem_filter.mp hb).2⟩
  exact (mem_filter.mp (hc U hu hh e he b)).2

end LinearArboricity.Signs
