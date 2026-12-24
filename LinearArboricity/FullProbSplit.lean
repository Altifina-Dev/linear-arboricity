import LinearArboricity.FullProbUnmerge

/-! Loop erasure on the original multigraph. Retain the open part
when it has an edge and every closed part deleted during erasure. -/

open Finset
open scoped Classical

namespace LinearArboricity.FullProb

open Signs

variable {V E : Type*} {g : Ends E V} {S : Finset E} {c : Ends E Bool} {P : V → Prop} {x : V}

def ShortWalk (g : Ends E V) (l : List (Signed E)) :=
  l ≠ [] ∧ (∃ v w, Route g v (l.map Prod.fst) w) ∧ ∀ y, leaves g y l ≤ 2

def Clean (P : V → Prop) (g : Ends E V) (c : Ends E Bool) (l : List (Signed E)) :=
  ShortWalk g l ∧ ∀ y, ¬ P y → total g c y l = 0

noncomputable def keep (p : List (Signed E)) (cs : List (List (Signed E))) :=
  if p = [] then cs else p::cs

lemma flatten_keep (p : List (Signed E)) (cs : List (List (Signed E))) :
    (keep p cs).flatten = p ++ cs.flatten := by
  by_cases hp : p = [] <;> simp [keep,hp]

lemma in_keep {p r : List (Signed E)} {cs : List (List (Signed E))} :
    r ∈ keep p cs → r = p ∧ p ≠ [] ∨ r ∈ cs := by
  by_cases hp : p = [] <;> simp [keep,hp]

lemma split_open {l : List (Signed E)} (h : OpenChain P g c l) :
    ∃ B : List (List (Signed E)), l.Perm B.flatten ∧ ∀ r ∈ B, Clean P g c r := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  obtain ⟨p,cs,hp,hn,hc,he⟩ := h.erase
  refine ⟨keep p cs,by rw [flatten_keep]; exact he,?_⟩
  intro r hr
  rcases in_keep hr with ⟨rfl,hr⟩|hr
  · refine ⟨⟨hr,⟨_,_,hp.forget⟩,at_most_two hn⟩,fun y hy => ?_⟩
    have ha' : a.1 ≠ y := fun h => hy (h ▸ ha)
    have hb' : b.1 ≠ y := fun h => hy (h ▸ hb)
    rw [hp.total_eq]
    simp [mark,ha',hb']
  obtain ⟨hr,hn,u,hu⟩ := hc r hr
  exact ⟨⟨hr,⟨_,_,hu.forget⟩,at_most_two hn⟩,fun y _ => by rw [hu.total_eq,sub_self]⟩

lemma split_many {C : List (List (Signed E))} (h : ∀ r ∈ C, OpenChain P g c r) :
    ∃ B : List (List (Signed E)), C.flatten.Perm B.flatten ∧ ∀ r ∈ B, Clean P g c r := by
  induction C with
  | nil => exact ⟨[],.refl _,by simp⟩
  | cons p C ih =>
    obtain ⟨B,hB,hb⟩ := split_open (h p (by simp))
    obtain ⟨D,hD,hd⟩ := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    refine ⟨B ++ D,by rw [List.flatten_cons,List.flatten_append]; exact hB.append hD,?_⟩
    intro r hr
    exact (List.mem_append.mp hr).elim (hb r) (hd r)

lemma free_walks [Fintype V] (hc : ConnectedAt g S x) (hx : P x)
    (he : ∀ y, ¬P y → ∃ k, degree g S y = 2*k) (c : Ends E Bool) :
    ∃ B : List (List (Signed E)), (project B.flatten).Nodup ∧
      (project B.flatten).toFinset = S ∧ ∀ r ∈ B, Clean P g c r := by
  obtain ⟨l,h,hn,hs⟩ := euler (merge_connected (P := P) hc) (merge_even hx he)
  obtain ⟨b,t,ht,hp,_⟩ := h.assign c true
  obtain ⟨C,hC,hc'⟩ := unmerge hx ht
  obtain ⟨B,hB,hb⟩ := split_many hc'
  have hh : (used l).Perm (project B.flatten) := by
    rw [← hp,← hC]
    exact hB.map (fun a => a.1.1)
  exact ⟨B,hh.nodup_iff.mp hn,by rw [← hs]; ext; simp only [List.mem_toFinset,hh.mem_iff],hb⟩

end LinearArboricity.FullProb
