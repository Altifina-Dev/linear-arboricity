import LinearArboricity.Telescope

/-! The distinguished walk can be empty. Every other piece has vanishing
sum at every vertex. The product determines the sole possible defect. -/

open Finset
open scoped Classical

namespace LinearArboricity.Signs

universe u v
variable {V : Type u} {E : Type v}

structure Plan (g : Ends E V) (c : Ends E Bool) (S : Finset E) (x : V)
    (p : List (Signed E)) (cs : List (List (Signed E))) : Prop where
  route : Route g x (p.map Prod.fst) x
  short : ∀ y, leaves g y p ≤ 2
  pieces : ∀ r ∈ cs, (∃ z, Route g z (r.map Prod.fst) z) ∧
    (∀ y, leaves g y r ≤ 2) ∧ (∀ y, total g c y r = 0)
  once : (project (p ++ cs.flatten)).Nodup
  covers : (project (p ++ cs.flatten)).toFinset = S
  sum : ∀ y, total g c y p = if x = y then 1 - ∏ e ∈ S, factor c e else 0

variable {g : Ends E V} {c : Ends E Bool} {S : Finset E} {x : V}

theorem signs (hc : ConnectedAt g S x) (he : EvenAt g S) (c : Ends E Bool) :
    ∃ p cs, Plan g c S x p cs := by
  obtain ⟨l,h,hn,hs⟩ := euler hc he
  obtain ⟨b,t,ht,hp,hb⟩ := h.assign c true
  obtain ⟨p,cs,hq,hq',hr,hperm⟩ := ht.erase
  have hh : (used l).Perm (project (p ++ cs.flatten)) := by
    rw [← hp]
    exact hperm.map (fun a => a.1.1)
  refine ⟨p,cs,hq.forget,at_most_two hq',?_,hh.nodup_iff.mp hn,?_,?_⟩
  · intro r hr'
    obtain ⟨_,hu,z,hz⟩ := hr r hr'
    exact ⟨⟨_,hz.forget⟩,at_most_two hu,fun y => by rw [hz.total_eq, sub_self]⟩
  · rw [← hs]
    ext e
    simp only [List.mem_toFinset, hh.mem_iff]
  · intro y
    rw [← List.prod_toFinset (factor c) hn, hs, show value true = 1 by rfl, one_mul] at hb
    rw [hq.total_eq]
    simp only [mark, hb, show value true = 1 by rfl]
    split <;> simp

end LinearArboricity.Signs
