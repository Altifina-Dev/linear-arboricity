import LinearArboricity.WaitingZone

/-! A choice of the bijections at the hubs gives a link graph of
maximum degree two, even with loops and parallel raw edges. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs

variable {V E : Type*} {g : Ends E V} {c : Ends E Bool}
    {X Y S R F : Finset E} {r : ℕ} {u v : V} {e f : E} {s : E → Bool}
    {hub : V → Prop} {a : E → Bool}

variable (h : ∀ v, hub v → ∑ e ∈ S, contribution g c v e (s e) = 0)
    (x : V → (from_signs g c S s hub h).Choice)

abbrev Link := Σ v, PositiveAt h v

lemma hub_link (i : Link h) : hub i.1 := by
  by_contra hn
  have hh := i.2.property
  simp [from_signs,hn] at hh

noncomputable def port (i : Link h) (b : Bool) : Dart E :=
  if b then (mate h x i.1 i.2).val else i.2.val

lemma port_eq (i : Link h) (b : Bool) :
    port h x i b = i.2.val ∨ port h x i b = (mate h x i.1 i.2).val := by
  cases b <;> simp [port]

lemma port_tail (i : Link h) (b : Bool) : tail g (port h x i b) = i.1 := by
  cases b
  · exact tail_left h (hub_link h i) i.2
  · exact tail_right h x (hub_link h i) i.2

lemma port_sign (i : Link h) (b : Bool) : positive c s (port h x i b) ↔ b = false := by
  cases b
  · have hh := i.2.property
    simp only [from_signs,mem_filter] at hh
    exact iff_of_true hh.2 rfl
  · have hh := (mate h x i.1 i.2).property
    simp only [from_signs,mem_filter] at hh
    exact iff_of_false hh.2 (by decide)

lemma port_mem (i : Link h) (b : Bool) : (port h x i b).1 ∈ S := by
  cases b
  · have hh := i.2.property
    simp only [from_signs,hub_link h i,if_true,endsAt,mem_filter,mem_product] at hh
    exact hh.1.1.1
  · have hh := (mate h x i.1 i.2).property
    simp only [from_signs,hub_link h i,if_true,endsAt,mem_filter,mem_product] at hh
    exact hh.1.1.1

lemma port_inj {i j : Link h} {b d : Bool} (he : port h x i b = port h x j d) :
    i = j ∧ b = d := by
  have hu := (port_tail h x i b).symm.trans ((congrArg (tail g) he).trans (port_tail h x j d))
  have hv : b = d := by
    have hh := (port_sign h x i b).symm.trans ((iff_of_eq (congrArg (positive c s) he)).trans
      (port_sign h x j d))
    cases b <;> cases d <;> simp_all
  refine ⟨?_,hv⟩
  rcases i with ⟨v,i⟩
  rcases j with ⟨w,j⟩
  change v = w at hu
  subst w
  have hh : i = j := pair_unique_index h x (port_eq h x ⟨v,i⟩ b)
    (he.symm ▸ port_eq h x ⟨v,j⟩ d)
  rw [hh]

noncomputable def incidence : Incidence (Link h) E where
  useEnd p := port h x p.1 p.2
  unique := by
    rintro ⟨i,b⟩ ⟨j,d⟩ he
    exact Prod.ext (port_inj h x he).1 (port_inj h x he).2

variable [Fintype V]

noncomputable def restrictedLinks (L : ℝ) (X : Finset E) (a : E → Bool) :=
  univ.filter fun i : Link h => i.2 ∈ limited h x L X a i.1

lemma charge_limit {L : ℝ} (i : Link h) (b : Bool) (hc : charged X a (port h x i b)) :
    i ∈ restrictedLinks h x L X a := by
  refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,.inr ?_⟩⟩
  cases b
  · exact .inl hc
  · exact .inr hc

end LinearArboricity.Terminal.Links
