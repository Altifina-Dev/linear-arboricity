import LinearArboricity.Flip

/-! The sign supplied to each piece is arbitrary. In particular, the
constrained sums away from the starting vertex vanish for every choice. -/

open Finset
open scoped Classical

namespace LinearArboricity.Signs

universe u v
variable {V : Type u} {E : Type v} {g : Ends E V} {c : Ends E Bool}
    {S : Finset E} {x : V} {p : List (Signed E)} {cs : List (List (Signed E))}

def applyFlips (u : List (Signed E) → Bool) (cs : List (List (Signed E))) :=
  (cs.map fun r => flip (u r) r).flatten

theorem flip_pieces (u : List (Signed E) → Bool)
    (hz : ∀ r ∈ cs, ∀ y, total g c y r = 0) :
    project (applyFlips u cs) = project cs.flatten ∧
      ∀ y, total g c y (applyFlips u cs) = 0 := by
  induction cs with
  | nil => exact ⟨rfl, by simp [total,applyFlips]⟩
  | cons r rs ih =>
    obtain ⟨he,h⟩ := ih (fun q hq => hz q (List.mem_cons_of_mem _ hq))
    have ht : applyFlips u (r :: rs) = flip (u r) r ++ applyFlips u rs := rfl
    rw [ht, List.flatten_cons, project_append, project_flip, he, project_append]
    exact ⟨rfl, fun y => by rw [total_append,total_flip,hz r (by simp),h,mul_zero,add_zero]⟩

theorem Plan.independent (h : Plan g c S x p cs) (b : Bool) (u : List (Signed E) → Bool) :
    ∃ f : E → Bool, (∀ a ∈ flip b p ++ applyFlips u cs, f a.1.1 = a.2) ∧
      ∀ y, ∑ e ∈ S, contribution g c y e (f e) =
        if x = y then value b * (1 - ∏ e ∈ S, factor c e) else 0 := by
  obtain ⟨he,hz⟩ := flip_pieces u (fun r hr => (h.pieces r hr).2.2)
  have heq : project (flip b p ++ applyFlips u cs) = project (p ++ cs.flatten) := by
    rw [project_append, project_flip, he, project_append]
  obtain ⟨f,hf,hs⟩ := decode_sum (p := flip b p ++ applyFlips u cs)
    (heq.symm ▸ h.once) (by rw [heq,h.covers]) g c
  refine ⟨f,hf,fun y => ?_⟩
  rw [hs,total_append,hz,total_flip,h.sum,add_zero]
  split <;> simp

end LinearArboricity.Signs
