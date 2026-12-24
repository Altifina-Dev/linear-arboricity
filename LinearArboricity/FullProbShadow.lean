import LinearArboricity.FullProbMoore
import LinearArboricity.FullProbDarts

/-! Forgetting parallel edge names preserves degrees when the
girth exceeds two. Every simple cycle lifts to a multigraph circuit. -/

open Finset
open scoped Classical

namespace LinearArboricity.FullProb

open Signs

variable {V E : Type*} {g : Ends E V} {S : Finset E} {r s : ℕ}

open SimpleGraph Terminal.Directions

def shadow (g : Ends E V) (S : Finset E) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ a : Dart E, a.1 ∈ S ∧ tail g a = x ∧ head g a = y
  symm _ _ h := by
    obtain ⟨hne,a,ha,rfl,rfl⟩ := h
    exact ⟨hne.symm,(a.1,!a.2),ha,rfl,by simp [head,tail]⟩
  loopless _ h := h.1 rfl

lemma shadow_degree [Fintype V] (hs : 0 < s) (hg : MultiGirth g S (2*s)) (x : V) :
    (shadow g S).degree x = Signs.degree g S x := by
  rw [← departure_degree,← card_neighborFinset_eq_degree]
  symm
  refine card_bij (fun a _ => head g a) ?_ ?_ ?_
  · intro a ha
    obtain ⟨h,hx⟩ := mem_filter.mp ha
    have hu := (mem_product.mp h).1
    rw [mem_neighborFinset]
    exact ⟨hx ▸ no_loop hs hg _ hu,a,hu,hx,rfl⟩
  · intro a ha b hb he
    obtain ⟨h,hx⟩ := mem_filter.mp ha
    obtain ⟨k,hy⟩ := mem_filter.mp hb
    exact no_parallel hs hg _ _ (mem_product.mp h).1 (mem_product.mp k).1 (hx.trans hy.symm) he
  · intro y hy
    rw [mem_neighborFinset] at hy
    obtain ⟨_,a,ha,ht,hh⟩ := hy
    exact ⟨a,mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_univ _⟩,ht⟩,hh⟩

noncomputable def pair (g : Ends E V) (e : E) := s(g e false,g e true)

lemma as_pair (g : Ends E V) (a : Dart E) : pair g a.1 = s(tail g a,head g a) := by
  rcases a with ⟨e,_|_⟩
  · rfl
  · exact Sym2.eq_swap

lemma lift_walk {x y : V} (p : (shadow g S).Walk x y) :
    ∃ l : List (Dart E), Route g x l y ∧ (used l).toFinset ⊆ S ∧
      (used l).map (pair g) = p.edges ∧ x :: l.map (head g) = p.support ∧ l.length = p.length := by
  induction p with
  | nil => exact ⟨[],.nil _,by simp,rfl,rfl,rfl⟩
  | @cons x y z ha p ih =>
    obtain ⟨l,hr,hs,he,hv,hl⟩ := ih
    obtain ⟨_,a,ha,rfl,rfl⟩ := ha
    refine ⟨a::l,.cons hr,?_,?_,?_,?_⟩
    · rw [used_cons,List.toFinset_cons]
      exact insert_subset ha hs
    · rw [used_cons,List.map_cons,as_pair,he,Walk.edges_cons]
    · rw [List.map_cons,hv,Walk.support_cons]
    · simp [hl]

lemma shadow_girth {L : ℕ} (hg : MultiGirth g S L) : Girth (shadow g S) L := by
  intro x p hp
  obtain ⟨l,hr,hs,he,hv,hl⟩ := lift_walk p
  have hn := hp.support_nodup
  rw [← hv,List.tail_cons] at hn
  rw [← hl]
  exact hg _ _ hr hs (List.Nodup.of_map _ (he.symm ▸ hp.edges_nodup)) hn
    (by have := hp.three_le_length; omega)

theorem multigraph_bound [Fintype V] [Nonempty V] (hr : 0 < r) (hs : 0 < s)
    (hg : MultiGirth g S (2*s)) (hd : ∀ x, r+1 ≤ Signs.degree g S x) :
    r^s < Fintype.card V := by
  refine moore hr hs (shadow_girth hg) fun x => ?_
  rw [shadow_degree hs hg]
  exact hd x

end LinearArboricity.FullProb
