import LinearArboricity.Conflicts

/-! A choice from six equally likely tickets has the right marginal
probabilities. The partner in a pair reads the tickets in reverse. -/

open Finset
open scoped Classical

namespace LinearArboricity.Separation

universe u

variable {V : Type u} [Fintype V] {C : V → Finset V} {k : ℕ} {u v w : V}

def palette (i : Fin 6) : Fin 3 := if i.val < 3 then 0 else if i.val < 5 then 1 else 2

def ticket (b : Bool) (i : Fin 6) := palette (if b then i else Fin.rev i)

theorem ticket_ne (i : Fin 6) : ticket true i ≠ ticket false i := by
  revert i
  decide

noncomputable def lead (B : Finset V) (x : V) : Bool :=
  if h : B.Nonempty then decide (h.choose = x) else false

omit [Fintype V] in
theorem lead_ne (h : u ≠ v) : lead {u,v} u ≠ lead {u,v} v := by
  have he : ({u,v} : Finset V).Nonempty := ⟨u,mem_insert_self _ _⟩
  have ht := he.choose_spec
  unfold lead
  rw [dif_pos he,dif_pos he]
  rcases mem_insert.mp ht with hh|hh
  · simp [hh,h]
  · simp [mem_singleton.mp hh,Ne.symm h]

abbrev Draw (V : Type u) := Finset V → Fin 6

noncomputable def color (C : V → Finset V) (x : Draw V) (u : V) :=
  ticket (lead (block C u) u) (x (block C u))

def ProperOn (C : V → Finset V) (T : Finset V) (f : V → Fin 3) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, v ∈ shared C u → f u ≠ f v

theorem Conflicts.proper (h : Conflicts C k) (x : Draw V) :
    ProperOn C (live C) (color C x) := by
  intro u hu v hv he
  have hn : u ≠ v := by rintro rfl; exact h.simple _ (mem_filter.mp he).1
  have hl := lead_ne hn
  unfold color
  rw [h.block_pair hu hv he,h.block_pair hv hu (shared_comm.mp he),pair_comm v u]
  cases h₁ : lead {u,v} u <;> cases h₂ : lead {u,v} v
  · exact (hl (h₁.trans h₂.symm)).elim
  · exact (ticket_ne _).symm
  · exact ticket_ne _
  · exact (hl (h₁.trans h₂.symm)).elim

theorem Conflicts.extend_once (h : Conflicts C k) (T : Finset V) (x : V)
    (hx : x ∉ T) (f : V → Fin 3) (hf : ProperOn C T f) :
    ∃ g, ProperOn C (insert x T) g ∧ ∀ u ∈ T, g u = f u := by
  have hh : ((shared C x).image f).card < (univ : Finset (Fin 3)).card := by
    have hc := card_image_le (s := shared C x) (f := f)
    have ht := (card_le_card (filter_subset (fun y => x ∈ C y) (C x))).trans (h.size x)
    exact lt_of_le_of_lt (hc.trans ht) (by simp)
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hh
  let g := fun y => if y = x then i else f y
  have hg (u : V) (hu : u ∈ T) : g u = f u := if_neg (by rintro rfl; contradiction)
  have hi' (u : V) (hu : u ∈ T) (he : u ∈ shared C x) : g x ≠ g u := by
    rw [hg u hu,show g x = i from if_pos rfl]
    exact fun eq => hi (mem_image.mpr ⟨u,he,eq.symm⟩)
  refine ⟨g,?_,hg⟩
  intro u hu v hv he
  rcases mem_insert.mp hu with rfl|hu
  · rcases mem_insert.mp hv with rfl|hv
    · exact (h.simple _ (mem_filter.mp he).1).elim
    · exact hi' _ hv he
  · rcases mem_insert.mp hv with hve|hv
    · rw [hve] at he ⊢
      exact (hi' _ hu (shared_comm.mp he)).symm
    · rw [hg u hu,hg v hv]
      exact hf u hu v hv he

theorem Conflicts.extend (h : Conflicts C k) (x : Draw V) :
    ∃ f, ProperOn C univ f ∧ ∀ u ∈ live C, f u = color C x u := by
  suffices hh : ∀ T : Finset V, ∃ f, ProperOn C (T ∪ live C) f ∧
      ∀ u ∈ live C, f u = color C x u by
        have ha := hh univ
        rwa [union_eq_left.mpr (subset_univ (live C))] at ha
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨color C x,by simpa using h.proper x,fun _ _ => rfl⟩
  | @insert u T _ ih =>
    rw [insert_union]
    by_cases hu : u ∈ T ∪ live C
    · rwa [insert_eq_of_mem hu]
    obtain ⟨f,hf,he⟩ := ih
    obtain ⟨g,hg,hg'⟩ := h.extend_once _ u hu f hf
    exact ⟨g,hg,fun v hv => (hg' v (mem_union_right _ hv)).trans (he v hv)⟩

end LinearArboricity.Separation
