import LinearArboricity.WaitingSpecified

/-! A bound on the number of possible passages after exposing the
continuations along the shorter side and up to the hidden suffix. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal
open Directions Sequence

variable {V A I : Type*} {G : SimpleGraph V} {s m D n : ℕ}
    {P : I → Sequence G} {π : Continuation V A} {x : V → A}

structure Collection (P : I → Sequence G) (s m n : ℕ) : Prop where
  girth : Girth G (2*s)
  positive : 0 < s
  lower : ∀ i, 2*s ≤ (P i).len
  upper : ∀ i, (P i).len ≤ m
  separate : ∀ i j, (P i).len = (P j).len →
    (∀ a, a ≤ (P i).len → (P i).atV a = (P j).atV a) → i = j
  ends : ∀ (b : Bool) (u v : V), ∃ T : Finset V, T.card ≤ n ∧
    ∀ i, (P i).turn b 0 = u → (P i).turn b 1 = v → (P i).turn b (P i).len ∈ T

namespace Collection

lemma fixed (h : Collection P s m n) (B : Finset I) (b : Bool) (k l : ℕ) (u v : V)
    (hb : ∀ i ∈ B, (P i).visible π b x s ∧ (P i).len = l ∧ k+s ≤ (P i).len ∧
      (P i).turn b k = u ∧ (P i).turn b (k+1) = v) :
    B.card ≤ n := by
  rcases B.eq_empty_or_nonempty with he|⟨j,hj⟩
  · simp [he]
  obtain ⟨T,ht,he⟩ := h.ends b ((P j).turn b 0) ((P j).turn b 1)
  have hu (i) (hi : i ∈ B) :
      (P i).turn b 0 = (P j).turn b 0 ∧ (P i).turn b 1 = (P j).turn b 1 := by
    obtain ⟨hp,hl,hs,hk,hv⟩ := hb i hi
    obtain ⟨hq,hl',_,hk',hv'⟩ := hb j hj
    exact first_known hp hq (hl.trans hl'.symm) hs (hk.trans hk'.symm) (hv.trans hv'.symm)
  refine le_trans (card_le_card_of_injOn (fun i => (P i).turn b (P i).len) ?_ ?_) ht
  · intro i hi
    exact he i (hu i hi).1 (hu i hi).2
  · intro i hi i' hi' hlast
    have hl := (hb i hi).2.1.trans (hb i' hi').2.1.symm
    exact h.separate i i' hl (all_known h.girth (hb i hi).1 (hb i' hi').1 hl hlast
      ((hu i hi).1.trans (hu i' hi').1.symm) ((hu i hi).2.trans (hu i' hi').2.symm))

lemma count [Fintype V] (h : Collection P s m n) (B : Finset I) (u : V)
    (hd : G.degree u ≤ D)
    (hb : ∀ i ∈ B, ∃ (b : Bool) (k : ℕ), k < (P i).len ∧ k+s ≤ (P i).len ∧
      (P i).turn b k = u ∧ (P i).visible π b x s) :
    B.card ≤ 2*(m*((m+1)*D))*n := by
  let C := (univ : Finset Bool) ×ˢ range m ×ˢ range (m+1) ×ˢ G.neighborFinset u
  let F (c : Bool × ℕ × ℕ × V) := B.filter fun i =>
    (P i).visible π c.1 x s ∧ (P i).len = c.2.2.1 ∧ c.2.1+s ≤ (P i).len ∧
      (P i).turn c.1 c.2.1 = u ∧ (P i).turn c.1 (c.2.1+1) = c.2.2.2
  have he : B ⊆ C.biUnion F := by
    intro i hi
    obtain ⟨b,k,hk,hs,hv,hp⟩ := hb i hi
    have ha := (P i).adjacent b k hk
    rw [hv] at ha
    refine mem_biUnion.mpr ⟨(b,k,(P i).len,(P i).turn b (k+1)),?_,
      mem_filter.mpr ⟨hi,hp,rfl,hs,hv,rfl⟩⟩
    simp only [C,mem_product,mem_univ,mem_range,mem_neighborFinset]
    have := h.upper i
    exact ⟨trivial,by omega,by omega,ha⟩
  refine (card_le_card he).trans (card_biUnion_le.trans ?_)
  have hf (c) (_ : c ∈ C) : (F c).card ≤ n :=
    h.fixed (π := π) (x := x) (F c) c.1 c.2.1 c.2.2.1 u c.2.2.2
      (fun _ hi => (mem_filter.mp hi).2)
  refine (sum_le_sum hf).trans ?_
  simp only [sum_const,smul_eq_mul,C,card_product,card_univ,Fintype.card_bool,
    card_range,card_neighborFinset_eq_degree]
  gcongr

end Collection
end LinearArboricity.Terminal
