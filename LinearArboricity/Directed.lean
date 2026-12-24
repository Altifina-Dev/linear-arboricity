import LinearArboricity.Signs

/-! No connectivity assumption is required for directed signs. In this
case each closed trail lifts to a closed trail, so we can extract and
split these trails one at a time. -/

open Finset
open scoped Classical

namespace LinearArboricity.Signs

universe u v
variable {V : Type u} {E : Type v} {g : Ends E V} {c : Ends E Bool}
    {S : Finset E} {x : V} {l : List (Dart E)}

def directed (E : Type v) : Ends E Bool := fun _ b => !b

theorem directed_factor (e : E) : factor (directed E) e = 1 := by
  simp [factor,directed,value]

structure Pieces (g : Ends E V) (c : Ends E Bool) (S : Finset E)
    (cs : List (List (Signed E))) : Prop where
  closed : ∀ p ∈ cs, Circuit (before g c) (after g c) p
  nodup : (project cs.flatten).Nodup
  covers : (project cs.flatten).toFinset = S

theorem directed_trail (h : Route g x l x) (hn : (used l).Nodup) :
    ∃ cs, Pieces g (directed E) (used l).toFinset cs := by
  obtain ⟨b,t,ht,hp,hb⟩ := h.assign (directed E) true
  rw [← List.prod_toFinset _ hn] at hb
  have he : b = true := by
    cases b
    · simp [directed_factor, value] at hb
    · rfl
  subst b
  obtain ⟨p,cs,hq,hq',hr,hperm⟩ := ht.erase
  have hh : (used l).Perm (project (p ++ cs.flatten)) := by
    rw [← hp]
    exact hperm.map (fun a => a.1.1)
  have hs : (project (p ++ cs.flatten)).toFinset = (used l).toFinset := by
    ext e
    simp only [List.mem_toFinset, hh.mem_iff]
  by_cases h : p = []
  · subst p
    rw [List.nil_append] at hs hh
    exact ⟨cs,hr,hh.nodup_iff.mp hn,hs⟩
  · refine ⟨p :: cs,fun r h' => ?_,hh.nodup_iff.mp hn,hs⟩
    rcases List.mem_cons.mp h' with rfl | h'
    · exact ⟨h,hq',_,hq⟩
    · exact hr _ h'

theorem Pieces.append {T : Finset E} {cs ds : List (List (Signed E))}
    (hc : Pieces g c S cs) (hd : Pieces g c T ds) (h : Disjoint S T) :
    Pieces g c (S ∪ T) (cs ++ ds) := by
  refine ⟨fun p hp => ?_, ?_, ?_⟩
  · exact (List.mem_append.mp hp).elim (hc.closed p) (hd.closed p)
  · rw [List.flatten_append,project_append,List.nodup_append]
    refine ⟨hc.nodup,hd.nodup,fun a ha b hb he => ?_⟩
    subst b
    rw [← hc.covers, ← hd.covers] at h
    exact disjoint_left.mp h (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
  · rw [List.flatten_append, project_append, List.toFinset_append,hc.covers,hd.covers]

theorem directed_pieces (he : EvenAt g S) :
    ∃ cs, Pieces g (directed E) S cs := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨e,he'⟩
    · exact ⟨[],by constructor <;> simp [project]⟩
    obtain ⟨l,t,hm⟩ := closed he (g e false)
    have hlt : S \ (used l).toFinset ⊂ S :=
      ⟨sdiff_subset, fun hh => (mem_sdiff.mp (hh he')).2
        (List.mem_toFinset.mpr (hm e he' false rfl))⟩
    obtain ⟨cs,hcs⟩ := directed_trail t.route t.nodup
    obtain ⟨ds,hds⟩ := ih _ hlt (t.even he)
    have hu := hcs.append hds disjoint_sdiff_self_right
    rw [union_sdiff_of_subset t.inside] at hu
    exact ⟨_,hu⟩

end LinearArboricity.Signs
