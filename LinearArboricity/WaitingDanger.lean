import LinearArboricity.WaitingTraceFragments

/-! The long returns through large hubs. The last vertex belongs to
one of the segments containing the first edge, or equals the base. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal
open LocalLemma Sequence Directions

variable {V A I : Type*} {G : SimpleGraph V} {h m L : ℕ} {R : I → Finset (Sym2 V)}
    {large : V → Prop} {T : I → SegmentTest V h} {a : I → Sym2 V → V}

def Danger (large : V → Prop) (R : I → Finset (Sym2 V)) (h m : ℕ) (Q : Sequence G) :=
  10*h ≤ Q.len ∧ Q.len ≤ m ∧ (∀ i, 0 < i → i < Q.len → large (Q.atV i)) ∧
    (Q.atV 0 = Q.atV Q.len ∨
      ∃ j, Q.edge 0 ∈ R j ∧ Q.edge (Q.len-1) ∈ R j)

variable [Fintype I]

lemma danger_family (hg : Girth G (8*h)) (hh : 1 ≤ h)
    (ht : ∀ i, Oriented large (R i) (T i) (a i))
    (hf : ∀ e, (univ.filter fun i => e ∈ R i).card ≤ L) :
    Collection (G := G) (rep (m := m) (bad := Danger large R h m))
      (4*h) m (L*(2*h)+1) := by
  refine ⟨by rwa [show 2*(4*h)=8*h by omega],by omega,?_,
    fun i => (rep_bad i).2.1,rep_eq,?_⟩
  · intro i
    have := (rep_bad i).1
    omega
  · intro b u v
    let B := univ.filter fun i => s(u,v) ∈ R i
    let S := B.biUnion fun i => (T i).ends
    have hs : S.card ≤ L*(2*h) := by
      refine card_biUnion_le.trans ((sum_le_sum (s := B) (fun i _ => (T i).small)).trans ?_)
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hf _)
    refine ⟨insert u S,(card_insert_le _ _).trans (Nat.add_le_add_right hs _),?_⟩
    intro i he he'
    subst u v
    let P := rep i
    change P.turn b P.len ∈ insert (P.turn b 0)
      ((univ.filter fun j => s(P.turn b 0,P.turn b 1) ∈ R j).biUnion fun j => (T j).ends)
    obtain ⟨hl,_,_,hp⟩ := (show Danger large R h m P from rep_bad i)
    rcases hp with he|⟨j,h1,h2⟩
    · apply mem_insert.mpr
      left
      cases b <;> simp [turn,he]
    · apply mem_insert_of_mem
      have hn : P.len-1+1=P.len := by omega
      unfold edge at h2
      rw [hn] at h2
      cases b
      · exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h1⟩,
          ((ht j).ends _ _ h2).2⟩
      · refine mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
        · change s(P.atV P.len,P.atV (P.len-1)) ∈ R j
          rwa [Sym2.eq_swap]
        · simpa [turn] using ((ht j).ends _ _ h1).1

omit [Fintype I] in
lemma danger_rare [Fintype A] {rule : Continuation V A} {p : V → A → ℝ} {δ : ℝ} {P : Sequence G}
    (_hh : 1 ≤ h) (hd : Danger large R h m P)
    (hr : ∀ v, large v → rare rule p δ v) (b : Bool) :
    2*h ≤ ((P.tailPath b (4*h)).filter (rare rule p δ)).card := by
  have he (v) (hv : v ∈ P.tailPath b (4*h)) : rare rule p δ v := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨hi,hi'⟩ := mem_Ioo.mp hi
    apply hr
    unfold turn
    split <;> exact hd.2.2.1 _ (by omega) (by omega)
  rw [filter_true_of_mem he, tailPath]
  have hi : Set.InjOn (P.turn b) ↑(Ioo (P.len-4*h) P.len) := by
    intro i hi j hj he
    obtain ⟨hi,hi'⟩ := mem_Ioo.mp hi
    obtain ⟨hj,hj'⟩ := mem_Ioo.mp hj
    exact P.distinct (by omega) hi' hj'.le he
  rw [card_image_of_injOn hi,Nat.card_Ioo]
  have := hd.1
  omega

end LinearArboricity.Terminal
