import LinearArboricity.Euler

/-! Completing a closed trail by splicing at a visited vertex. -/

open Finset
open scoped Classical

namespace LinearArboricity.Signs

universe u v
variable {V : Type u} {E : Type v}
  {g : Ends E V} {x : V} {l : List (Dart E)} {S : Finset E}

theorem TrailIn.grow (h : TrailIn g S x l x) (hc : ConnectedAt g S x)
    (he : EvenAt g S) (hn : (used l).toFinset ≠ S) :
    ∃ r, TrailIn g S x r x ∧ (used l).toFinset ⊂ (used r).toFinset := by
  obtain ⟨e,he',b,hb⟩ := h.visit hc hn
  obtain ⟨t,ht,hu⟩ := closed (h.even he) (g e b)
  obtain ⟨r,hr,hp⟩ := h.route.splice hb ht.route
  have hd : List.Disjoint (used l) (used t) := fun _ h1 h2 =>
    (mem_sdiff.mp (ht.inside (List.mem_toFinset.mpr h2))).2 (List.mem_toFinset.mpr h1)
  have heq : (used r).toFinset = (used l).toFinset ∪ (used t).toFinset := by
    ext a
    simp [hp.mem_iff]
  refine ⟨r, ⟨hr, hp.nodup_iff.mpr (List.nodup_append.mpr
    ⟨h.nodup,ht.nodup,fun _ ha _ hb eq => hd (eq ▸ ha) hb⟩), ?_⟩, ?_⟩
  · rw [heq]
    exact union_subset h.inside (ht.inside.trans sdiff_subset)
  · rw [heq]
    exact ⟨subset_union_left, fun hh => (mem_sdiff.mp he').2
      (hh (mem_union_right _ (List.mem_toFinset.mpr (hu e he' b rfl))))⟩

theorem euler (hc : ConnectedAt g S x) (he : EvenAt g S) :
    ∃ l, Route g x l x ∧ (used l).Nodup ∧ (used l).toFinset = S := by
  suffices ∀ n : ℕ, ∀ l, TrailIn g S x l x → S.card ≤ n + (used l).toFinset.card →
      ∃ r, Route g x r x ∧ (used r).Nodup ∧ (used r).toFinset = S from
    this S.card [] ⟨.nil _,by simp,by simp⟩ (by simp)
  intro n
  induction n with
  | zero =>
    intro l h hh
    exact ⟨l,h.route,h.nodup,eq_of_subset_of_card_le h.inside (by simpa using hh)⟩
  | succ n ih =>
    intro l h hh
    by_cases hn : (used l).toFinset = S
    · exact ⟨l,h.route,h.nodup,hn⟩
    obtain ⟨r, hr, hlt⟩ := h.grow hc he hn
    have := card_lt_card hlt
    exact ih r hr (by omega)

end LinearArboricity.Signs
