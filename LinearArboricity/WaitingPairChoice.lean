import LinearArboricity.WaitingChildren

/-! No activation is needed in a group without tags. At every vertex
each prescribed pair has probability at most one half. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Free
open LocalLemma Sampling Sequence Trace Directions

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {s : Sym2 V → Bool}
    {v u w z : V} {S : Slots G s} {hs : H ≤ G} {y : V → Bool}
    {l m N t : ℕ}

lemma choose (S : Slots G s) (hg : Girth G (17*l)) (hl : 0 < l)
    (hd : ∀ v, G.degree v ≤ 4)
    (hu : (1/2 : ℝ)^(4*l) + m*((2*(m*((m+1)*(4 : ℝ)))*5^l)*(1/2)^(4*l)) ≤ 1/4) :
    ∃ y, Clear G (S.rule le_rfl) y l m := by
  have hg' : Girth G (16*l) := fun v p hp => lt_of_le_of_lt (by omega) (hg v p hp)
  have he (P : Sequence G) (hp : close l m P) (b : Bool) :
      4*l ≤ ((P.tailPath b (8*l)).filter (rare (S.rule le_rfl) fair (1/2))).card := by
    rw [filter_true_of_mem (fun v _ => S.rare_edge le_rfl v),tailPath]
    have hi : Set.InjOn (P.turn b) ↑(Ioo (P.len-8*l) P.len) := by
      intro i hi j hj he
      obtain ⟨hi,hi'⟩ := mem_Ioo.mp hi
      obtain ⟨_,hj⟩ := mem_Ioo.mp hj
      exact P.distinct (by omega) hi' hj.le he
    rw [card_image_of_injOn hi,Nat.card_Ioo]
    have := hp.1
    omega
  obtain ⟨y,_,hy⟩ := exclude hg' hl hd fair_pos fair_sum he hu
  exact ⟨y,hg',fun u v => S.proper le_rfl v u _,hy⟩

omit [Fintype V] in
lemma restricted (S : Slots G s) (hs : H ≤ G) (hp : ∀ P : Sequence G,
    close l m P → ¬ P.passage (S.rule le_rfl) y) (hg : Girth G (16*l)) :
    Clear H (S.rule hs) y l m := by
  have hc : Clear G (S.rule le_rfl) y l m :=
    ⟨hg,fun u v => S.proper le_rfl v u _,hp⟩
  have ht := hc.restrict hs
  refine ⟨ht.girth,fun u v => S.proper hs v u _,?_⟩
  intro P hP h
  refine ht.avoids P hP ?_
  intro i hi hi'
  obtain ⟨h1,h2,h3⟩ := h i hi hi'
  exact ⟨hs h1,hs h2,h3⟩

omit [Fintype V] in
lemma larger_pass (S : Slots G s) (hs : H ≤ G) {P : Sequence H}
    (h : P.passage (S.rule hs) y) : P.passage (S.rule le_rfl) y := by
  intro i hi hi'
  obtain ⟨h1,h2,h3⟩ := h i hi hi'
  exact ⟨hs h1,hs h2,h3⟩

end LinearArboricity.Terminal.Free
