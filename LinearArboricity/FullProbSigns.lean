import LinearArboricity.FullProbFlips

/-! Signs and independent walk reversals for a component. The component
is specified by its edge names S and a vertex x. Outside vertices have
degree zero, so including them among the constrained vertices is harmless. -/

open Finset
open scoped Classical

namespace LinearArboricity.FullProb

open Signs

variable {V E : Type*} {g : Ends E V} {S : Finset E} {c : Ends E Bool} {P : V → Prop} {x : V}

/-- Lemma 3.7. The value true preserves a walk's signs and false reverses
all of them. The absolute value of every constrained sum is fixed. -/
theorem sign_component [Fintype V] (hc : ConnectedAt g S x)
    (he : ∀ y, degree g S y = 1 ∨ ∃ k, degree g S y = 2*k) (c : Ends E Bool) :
    ∃ B : Blocks E, (project B.flatten).Nodup ∧ (project B.flatten).toFinset = S ∧
      (∀ r ∈ B, ShortWalk g r) ∧
      ∀ u : List (Signed E) → Bool, ∃ f, Assigned B u f ∧
        ∀ y, degree g S y ≠ 1 → |∑ e ∈ S, contribution g c y e (f e)| =
          if (∀ v, degree g S v ≠ 1) ∧ x = y ∧ (∏ e ∈ S, factor c e) ≠ 1 then 2 else 0 := by
  by_cases h : ∀ v, degree g S v ≠ 1
  · have hh : EvenAt g S := fun v => (he v).resolve_left (h v)
    obtain ⟨p,cs,hp,hf⟩ := even_signs hc hh c
    let B := retain (p::cs)
    have hB : B.flatten = p ++ cs.flatten := flatten_retain _
    refine ⟨B,by rw [hB]; exact hp.once,by rw [hB]; exact hp.covers,?_,?_⟩
    · intro r hr
      obtain ⟨hr,hn⟩ := List.mem_filter.mp hr
      refine ⟨of_decide_eq_true hn,?_⟩
      rcases List.mem_cons.mp hr with rfl|hr
      · exact ⟨⟨_,_,hp.route⟩,hp.short⟩
      obtain ⟨⟨v,hv⟩,hr,_⟩ := hp.pieces r hr
      exact ⟨⟨v,v,hv⟩,hr⟩
    · intro u
      obtain ⟨f,ha,hf'⟩ := hf (u p) u
      have hh' : Assigned (p::cs) u f := assigned ha
      refine ⟨f,fun r hr => hh' r (List.mem_filter.mp hr).1,fun y _ => ?_⟩
      simp only [hf',and_iff_right h]
      split
      · cases u p <;> decide
      · exact abs_zero
  · have hn := h
    push_neg at hn
    obtain ⟨v,hv⟩ := hn
    let P (v) := degree g S v = 1
    obtain ⟨B,hB,hs,hb⟩ := free_walks (P := P) (rooted_leaf hc hv) hv
      (fun y hy => (he y).resolve_left hy) c
    refine ⟨B,hB,hs,fun r hr => (hb r hr).1,fun u => ?_⟩
    obtain ⟨f,hf,hz⟩ := free_flips hB hs hb u
    exact ⟨f,hf,fun y hy => by rw [hz y hy]; simp [h]⟩

end LinearArboricity.FullProb
