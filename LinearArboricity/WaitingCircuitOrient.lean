import LinearArboricity.WaitingThird

/-! Orienting a circuit with at most one outgoing edge at every
vertex. Minimality forbids a proper closed portion of an Euler trail. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs

variable {V E : Type*} {g : Ends E V} {c : Ends E Bool}
    {X Y Z R : Finset E} {r : ℕ} {x y : V} {l : List (Dart E)}

lemma before (h : Route g x l y) {d : Dart E} (hd : d ∈ l) :
    ∃ p u, l = p ++ d::u ∧ Route g x p (tail g d) := by
  induction h with
  | nil => simp at hd
  | @cons a l y h ih =>
    rcases List.mem_cons.mp hd with he|he
    · subst d
      exact ⟨[],l,rfl,.nil _⟩
    · obtain ⟨p,u,hp,h'⟩ := ih he
      exact ⟨a::p,u,by rw [hp,List.cons_append],.cons h'⟩

lemma closed_even (h : Route g x l x) (hn : (used l).Nodup) :
    EvenAt g (used l).toFinset := by
  intro v
  obtain ⟨k,hk⟩ := h.count hn v
  exact ⟨k,by omega⟩

lemma Circuit.tail_injective (hx : Circuit g X) (h : Route g x l y)
    (hu : (used l).Nodup) (hs : (used l).toFinset ⊆ X) :
    ∀ a ∈ l, ∀ b ∈ l, tail g a = tail g b → a = b := by
  induction h with
  | nil => simp
  | @cons a l y h ih =>
    have hne (d) (hd : d ∈ l) : tail g d ≠ tail g a := by
      intro he
      obtain ⟨p,u,hp,ht⟩ := before h hd
      rw [he] at ht
      have hh : Route g (tail g a) (a::p) (tail g a) := .cons ht
      have heq : used (a::l) = used (a::p) ++ used (d::u) := by
        rw [hp,← List.cons_append,used_append]
      rw [heq,List.nodup_append] at hu
      rw [heq] at hs
      have hsub : (used (a::p)).toFinset ⊆ X :=
        fun e he => hs (List.mem_toFinset.mpr (List.mem_append.mpr
          (.inl (List.mem_toFinset.mp he))))
      have hv : d.1 ∈ X := hs (List.mem_toFinset.mpr (List.mem_append.mpr
        (.inr (by simp))))
      have hw : (used (a::p)).toFinset.Nonempty := ⟨a.1,by simp⟩
      have hi := hx.minimal _ hsub hw (closed_even hh hu.1) hv
      exact hu.2.2 _ (List.mem_toFinset.mp hi) d.1 (by simp) rfl
    rw [used_cons,List.nodup_cons] at hu
    have hl : (used l).toFinset ⊆ X :=
      fun z hz => hs (List.mem_toFinset.mpr (List.mem_cons.mpr (.inr (List.mem_toFinset.mp hz))))
    intro b hb d hd he
    rcases List.mem_cons.mp hb with rfl|hb' <;> rcases List.mem_cons.mp hd with rfl|hd'
    · rfl
    · exact False.elim (hne d hd' he.symm)
    · exact False.elim (hne b hb' he)
    · exact ih hu.2 hl _ hb' _ hd' he

lemma Circuit.orient (hx : Circuit g X) :
    ∃ b : E → Bool, ∀ e ∈ X, ∀ f ∈ X, g e (b e) = g f (b f) → e = f := by
  obtain ⟨e,he⟩ := hx.nonempty
  obtain ⟨l,h,hu⟩ := closed hx.even (g e false)
  have he' : (used l).toFinset.Nonempty := ⟨e,List.mem_toFinset.mpr (hu e he false rfl)⟩
  have hh := hx.minimal _ h.inside he' (closed_even h.route h.nodup)
  have hb (f) : ∃ b : Bool, f ∈ X → (f,b) ∈ l := by
    by_cases hf : f ∈ X
    · obtain ⟨⟨j,b⟩,hj,heq⟩ := List.mem_map.mp (List.mem_toFinset.mp (hh hf))
      change j = f at heq
      subst j
      exact ⟨b,fun _ => hj⟩
    · exact ⟨false,fun h => False.elim (hf h)⟩
  choose b hb using hb
  refine ⟨b,fun i hi j hj h' => ?_⟩
  exact congrArg Prod.fst (hx.tail_injective h.route h.nodup h.inside _ (hb i hi) _ (hb j hj) h')

end LinearArboricity.Terminal.Links
