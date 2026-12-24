import LinearArboricity.Changes
import LinearArboricity.Directed

/-! Simultaneous error bound after the cuts in all pieces. Each block
with no cuts still has its own independent initial sign. -/

open Finset
open scoped Classical

namespace LinearArboricity.Signs

universe u v
variable {V : Type u} {E : Type v} {g : Ends E V} {c : Ends E Bool}
    {S : Finset E} {cs : List (List (Signed E))}

def cutAll (u : Signed E → Option Bool) (v : List (Signed E) → Bool)
    (cs : List (List (Signed E))) :=
  (cs.map fun p => paint u (last u (v p) p) p).flatten

theorem cutAll_project (u : Signed E → Option Bool) (v : List (Signed E) → Bool)
    (cs : List (List (Signed E))) : project (cutAll u v cs) = project cs.flatten := by
  induction cs with
  | nil => rfl
  | cons p cs ih =>
    change project (paint u (last u (v p) p) p ++ cutAll u v cs) = project (p ++ cs.flatten)
    rw [project_append,project_append,paint_project,ih]

theorem cutAll_total (hc : ∀ p ∈ cs, Circuit (before g c) (after g c) p)
    (u : Signed E → Option Bool) (v : List (Signed E) → Bool) (x : V) :
    |total g c x (cutAll u v cs)| ≤ 2 * charges g x u cs.flatten := by
  induction cs with
  | nil => simp [total,cutAll,charges]
  | cons p cs ih =>
    have h := ih (fun q hq => hc q (List.mem_cons_of_mem _ hq))
    obtain ⟨z,hz⟩ := (hc p (by simp)).2.2
    have hh := hz.loss u x (last u (v p) p)
    have hb : last u (last u (v p) p) p = last u (v p) p := by
      rcases last_cases u p with he | he
      · exact he _
      · exact he _ _
    rw [hb,sub_add_cancel] at hh
    change |total g c x (paint u (last u (v p) p) p ++ cutAll u v cs)| ≤
      2 * charges g x u (p ++ cs.flatten)
    have he : charges g x u (p ++ cs.flatten) =
        charges g x u p + charges g x u cs.flatten := by simp [charges]
    rw [total_append,he,mul_add]
    exact (abs_add_le _ _).trans (add_le_add hh h)

theorem Pieces.cut (h : Pieces g c S cs) (u : Signed E → Option Bool)
    (v : List (Signed E) → Bool) :
    ∃ f : E → Bool, (∀ a ∈ cutAll u v cs, f a.1.1 = a.2) ∧
      ∀ x, |∑ e ∈ S, contribution g c x e (f e)| ≤ 2 * charges g x u cs.flatten := by
  obtain ⟨f,hf,hs⟩ := decode_sum (p := cutAll u v cs)
    (by rw [cutAll_project]; exact h.nodup) (by rw [cutAll_project,h.covers]) g c
  exact ⟨f,hf,fun x => by rw [hs]; exact cutAll_total h.closed u v x⟩

end LinearArboricity.Signs
