import LinearArboricity.Trail

/-! Euler circuits of even multigraphs. A maximal trail closes by parity.
If it omits an edge, splice in another closed trail at a visited vertex. -/

open Finset
open scoped Classical

namespace LinearArboricity.Signs

universe u v
variable {V : Type u} {E : Type v}
  {g : Ends E V} {x y : V} {l : List (Dart E)} {S : Finset E}

def EvenAt (g : Ends E V) (S : Finset E) :=
  ∀ x, ∃ k : ℕ, degree g S x = 2 * k

def ConnectedAt (g : Ends E V) (S : Finset E) (x : V) :=
  ∀ T : Finset V, x ∈ T → (∀ e ∈ S, ∀ b, g e b ∈ T → g e (!b) ∈ T) →
    ∀ e ∈ S, ∀ b, g e b ∈ T

structure TrailIn (g : Ends E V) (S : Finset E) (x : V) (l : List (Dart E)) (y : V) : Prop where
  route : Route g x l y
  nodup : (used l).Nodup
  inside : (used l).toFinset ⊆ S

theorem greedy (g : Ends E V) (S : Finset E) (x : V) :
    ∃ (l : List (Dart E)) (y : V), TrailIn g S x l y ∧
      ∀ e ∈ S, ∀ b, g e b = y → e ∈ used l := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases h : ∃ e ∈ S, ∃ b, g e b = x
    · obtain ⟨e,he,b,rfl⟩ := h
      obtain ⟨l,y,t,hy⟩ := ih (S.erase e) (erase_ssubset he) (g e (!b))
      have hn : e ∉ used l := fun hh =>
        (mem_erase.mp (t.inside (List.mem_toFinset.mpr hh))).1 rfl
      refine ⟨(e,b) :: l, y, ⟨Route.cons (a := (e,b)) t.route, by simp [hn,t.nodup], ?_⟩, ?_⟩
      · rw [used_cons, List.toFinset_cons]
        exact insert_subset he (t.inside.trans (erase_subset _ _))
      · intro f hf c hc
        by_cases he' : f = e
        · exact List.mem_cons.mpr (.inl he')
        · exact List.mem_cons.mpr (.inr (hy f (mem_erase.mpr ⟨he',hf⟩) c hc))
    · exact ⟨[], x, ⟨.nil _, by simp, by simp⟩, fun e he b hb => (h ⟨e,he,b,hb⟩).elim⟩

theorem TrailIn.deg (h : TrailIn g S x l y) (z : V) :
    degree g (S \ (used l).toFinset) z + degree g (used l).toFinset z = degree g S z := by
  unfold degree
  exact sum_sdiff h.inside

theorem closed (he : EvenAt g S) (x : V) :
    ∃ l, TrailIn g S x l x ∧ ∀ e ∈ S, ∀ b, g e b = x → e ∈ used l := by
  obtain ⟨l,y,t,hy⟩ := greedy g S x
  have hh : degree g (S \ (used l).toFinset) y = 0 := by
    refine sum_eq_zero fun e h => ?_
    have hn (b) : g e b ≠ y := fun eq => (mem_sdiff.mp h).2
      (List.mem_toFinset.mpr (hy e (mem_sdiff.mp h).1 b eq))
    simp [inc, hn]
  have hd := t.deg y
  obtain ⟨k,hk⟩ := t.route.count t.nodup y
  obtain ⟨n,hn⟩ := he y
  have hxy : x = y := by
    by_contra h
    simp [h] at hk
    omega
  subst y
  exact ⟨l,t,hy⟩

theorem TrailIn.even (h : TrailIn g S x l x) (he : EvenAt g S) :
    EvenAt g (S \ (used l).toFinset) := by
  intro z
  obtain ⟨k,hk⟩ := h.route.count h.nodup z
  obtain ⟨n,hn⟩ := he z
  have hd := h.deg z
  exact ⟨n - k, by omega⟩

theorem TrailIn.visit (h : TrailIn g S x l x) (hc : ConnectedAt g S x)
    (hn : (used l).toFinset ≠ S) :
    ∃ e ∈ S \ (used l).toFinset, ∃ b, g e b ∈ vertices g x l := by
  by_contra! hno
  have hsub (e) (he : e ∈ S) (b) (hb : g e b ∈ vertices g x l) : e ∈ used l := by
    by_contra he'
    exact hno e (mem_sdiff.mpr ⟨he,mt List.mem_toFinset.mp he'⟩) b hb
  have hh := hc (vertices g x l) (by simp [vertices])
    (fun e he b hb => h.route.contains (hsub e he b hb) _)
  exact hn (Subset.antisymm h.inside fun e he =>
    List.mem_toFinset.mpr (hsub e he false (hh e he false)))

end LinearArboricity.Signs
