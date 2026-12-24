import LinearArboricity.Scattered

/-! A negative component can be balanced by adding one loop at its
chosen hub. Hence the same circuit construction and the same cut
rule apply in the three conflict rounds. -/

open Finset
open scoped Classical

namespace LinearArboricity.Signs

universe u v
variable {E : Type u} {V : Type v} {S : Finset E} {x : V}
    {g : Ends E V} {c : Ends E Bool}

theorem positive_pieces (hc : ConnectedAt g S x) (he : EvenAt g S)
    (hf : ∏ e ∈ S, factor c e = 1) : ∃ cs, Pieces g c S cs := by
  obtain ⟨l,h,hn,hs⟩ := euler hc he
  obtain ⟨b,t,ht,hp,hb⟩ := h.assign c true
  rw [← List.prod_toFinset _ hn,hs,hf,mul_one] at hb
  have he : b = true := by
    cases b
    · contradiction
    · rfl
  subst b
  obtain ⟨p,cs,hq,hq',hr,hperm⟩ := ht.erase
  have hh : (used l).Perm (project (p ++ cs.flatten)) := by
    rw [← hp]
    exact hperm.map (fun a => a.1.1)
  have ht : (project (p ++ cs.flatten)).toFinset = S := by
    rw [← hs]
    ext e
    simp only [List.mem_toFinset, hh.mem_iff]
  by_cases h : p = []
  · subst p
    rw [List.nil_append] at ht hh
    exact ⟨cs,hr,hh.nodup_iff.mp hn,ht⟩
  · refine ⟨p :: cs,fun r h' => ?_,hh.nodup_iff.mp hn,ht⟩
    rcases List.mem_cons.mp h' with rfl | h'
    · exact ⟨h,hq',_,hq⟩
    · exact hr _ h'

def loops (g : Ends E V) : Ends (E ⊕ V) V := Sum.elim g (fun v _ => v)

def both (V : Type v) (c : Ends E Bool) : Ends (E ⊕ V) Bool :=
  Sum.elim c (fun _ _ => true)

theorem close_component (hc : ConnectedAt g S x) (he : EvenAt g S)
    (c : Ends E Bool) : ∃ (T : Finset V), T ⊆ {x} ∧
      ∃ cs, Pieces (loops g) (both V c) (S.disjSum T) cs := by
  let T : Finset V := if ∏ e ∈ S, factor c e = 1 then ∅ else {x}
  have ht : T ⊆ {x} := by unfold T; split <;> simp
  have ha : ConnectedAt (loops g) (S.disjSum T) x := by
    intro W hx hw
    have hh := hc W hx (fun e he b => hw (.inl e) (by simpa using he) b)
    rintro (e|y) hy b
    · exact hh e (by simpa using hy) b
    · have he : y = x := mem_singleton.mp (ht (by simpa using hy))
      exact he.symm ▸ hx
  have hb : EvenAt (loops g) (S.disjSum T) := by
    intro y
    obtain ⟨k,hk⟩ := he y
    unfold degree at *
    rw [sum_disjSum]
    by_cases h : ∏ e ∈ S, factor c e = 1
    · exact ⟨k,by simpa [T,h,loops,inc] using hk⟩
    by_cases hh : x = y
    · subst y
      refine ⟨k+1,?_⟩
      simp [T,h,inc,loops] at hk ⊢
      omega
    · exact ⟨k,by simpa [T,h,inc,loops,hh] using hk⟩
  refine ⟨T,ht,positive_pieces ha hb ?_⟩
  rw [prod_disjSum]
  change (∏ e ∈ S, factor c e) * (∏ v ∈ T, factor (both V c) (.inr v)) = 1
  have hh (v : V) : factor (both V c) (.inr v) = -1 := by rfl
  rcases factor_cases c S with h|h <;> simp [T,h,hh]

theorem loop_contribution (c : Ends E Bool) (g : Ends E V) (x : V)
    (T : Finset V) (s : E ⊕ V → Bool) (S : Finset E) :
    (∑ e ∈ S.disjSum T, contribution (loops g) (both V c) x e (s e)) =
      (∑ e ∈ S, contribution g c x e (s (.inl e))) +
        if x ∈ T then 2 * value (s (.inr x)) else 0 := by
  rw [sum_disjSum]
  congr 1
  have he (v : V) : contribution (loops g) (both V c) x (.inr v) (s (.inr v)) =
      if v = x then 2 * value (s (.inr x)) else 0 := by
    by_cases h : v = x
    · subst v
      cases h' : s (.inr x) <;> norm_num [contribution,loops,both,value,h']
    · simp [contribution,loops,h]
  simp [he]

end LinearArboricity.Signs
