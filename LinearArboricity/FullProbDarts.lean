import LinearArboricity.Trail

/-! Girth for a multigraph uses named edges and distinct vertices on
the return walk. A loop and two parallel edges are circuits of length
one and two respectively. -/

open Finset
open scoped Classical

namespace LinearArboricity.FullProb

open Signs

variable {V E : Type*} {g : Ends E V} {S : Finset E} {r s : ℕ}

def MultiGirth (g : Ends E V) (S : Finset E) (L : ℕ) :=
  ∀ x (l : List (Dart E)), Route g x l x → (used l).toFinset ⊆ S →
    (used l).Nodup → (l.map (head g)).Nodup → 0 < l.length → L < l.length

noncomputable def departures (g : Ends E V) (S : Finset E) (v : V) :=
  (S ×ˢ univ).filter fun a => tail g a = v

lemma departure_degree (g : Ends E V) (S : Finset E) (v : V) :
    (departures g S v).card = degree g S v := by
  have hc : (departures g S v).card = ∑ a ∈ S ×ˢ (univ:Finset Bool),
      if tail g a = v then (1:ℕ) else 0 := by simp [departures]
  rw [hc,Finset.sum_product]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool,add_comm]
  rfl

lemma no_loop (hs : 0 < s) (hg : MultiGirth g S (2*s)) (a : Dart E) (ha : a.1 ∈ S) :
    tail g a ≠ head g a := by
  intro he
  have hh : Route g (tail g a) [a] (tail g a) :=
    .cons (a := a) (by rw [he]; exact .nil _)
  have := hg _ _ hh (by simpa using ha) (by simp) (by simp) (by simp)
  simp at this
  omega

lemma no_parallel (hs : 0 < s) (hg : MultiGirth g S (2*s)) (a b : Dart E)
    (ha : a.1 ∈ S) (hb : b.1 ∈ S) (ht : tail g a = tail g b) (hh : head g a = head g b) :
    a = b := by
  by_cases he : a.1 = b.1
  · rcases a with ⟨e,i⟩
    rcases b with ⟨f,j⟩
    change e = f at he
    subst f
    cases i <;> cases j
    · rfl
    · exact (no_loop hs hg (e,false) ha ht).elim
    · exact (no_loop hs hg (e,true) ha ht).elim
    · rfl
  let c : Dart E := (b.1,!b.2)
  have ht' : tail g c = head g a := hh.symm
  have hh' : head g c = tail g a := by rw [ht]; simp [head,tail,c]
  have hr : Route g (tail g a) [a,c] (tail g a) := by
    refine .cons (a := a) ?_
    rw [← ht']
    exact .cons (a := c) (by rw [hh']; exact .nil _)
  have hn : head g a ≠ head g c := by rw [hh']; exact (no_loop hs hg _ ha).symm
  have := hg _ _ hr (by simp [c]; exact insert_subset ha (singleton_subset_iff.mpr hb)) (by simp [c,he]) (by simp [hn]) (by simp)
  simp at this
  omega

end LinearArboricity.FullProb
