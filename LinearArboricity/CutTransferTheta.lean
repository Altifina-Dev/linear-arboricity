import LinearArboricity.CutTransferCircuit

/-! Two internally disjoint paths of congruent even lengths form a cycle of length 0 mod 4. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut.Quad

variable {U : Type*} {R : U → U → Prop} {S A B D H : Finset U} {c : U → Bool}
    {d k r : ℕ} {u v x y : U}

def Found (R : U → U → Prop) (S : Finset U) (r : ℕ) :=
  ∃ x P, Circuit R S x P ∧ (P.length+1) % 4 = 0 ∧ P.length + 1 ≤ 4*r+4

theorem pair {P Q : List U} (hb : B ⊆ S) (hh : H ⊆ S) (hd : Disjoint B H)
    (hp : (x :: (P ++ [y])).IsChain R) (hq : (y :: (Q ++ [x])).IsChain R)
    (hn : (x :: (P ++ [y])).Nodup) (hs : ∀ a ∈ x :: (P ++ [y]), a ∈ B)
    (hn' : Q.Nodup) (hs' : ∀ a ∈ Q, a ∈ H)
    (he : (P.length + Q.length + 2) % 4 = 0) (hl : P.length + Q.length + 2 ≤ 4*r+4) :
    Found R S r := by
  refine ⟨x, P ++ y :: Q, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · have hh : ((x :: (P ++ [y])) ++ Q).Nodup := by
      exact List.nodup_append.mpr ⟨hn, hn', fun a ha b hb hab ↦
        disjoint_left.mp hd (hs _ ha) (hab.symm ▸ hs' _ hb)⟩
    simpa only [List.cons_append, List.append_assoc, List.singleton_append] using hh
  · intro a ha
    rw [show y :: Q = [y] ++ Q from rfl, ← List.append_assoc, ← List.cons_append] at ha
    exact (List.mem_append.mp ha).elim (fun h ↦ hb (hs _ h)) (fun h ↦ hh (hs' _ h))
  · rw [List.append_assoc, List.cons_append, List.isChain_cons_split]
    exact ⟨hp,hq⟩
  all_goals simp only [List.length_append, List.length_cons]; omega

theorem reverse_chain {P : List U} (hs : ∀ x y, R x y → R y x)
    (h : (x :: (P ++ [y])).IsChain R) : (y :: (P.reverse ++ [x])).IsChain R := by
  have he : flip R = R := funext fun a ↦ funext fun b ↦ propext ⟨hs b a, hs a b⟩
  have hr := List.isChain_reverse (l := x :: (P ++ [y])) (R := R)
  rw [he] at hr
  simpa using hr.mpr h

theorem theta {P : List U} (hs : ∀ x y, R x y → R y x)
    (hb : B ⊆ S) (hh : H ⊆ S) (hd : Disjoint B H)
    (h : Circuit R B x (u :: y :: P)) (hjoin : Joined R H r y x)
    (hl : P.length + 2 ≤ 2*r) (ho : P.length % 2 = 1) : Found R S r := by
  by_cases he : (P.length+3) % 4 = 0
  · exact ⟨x, u :: y :: P, ⟨h.distinct, fun a ha ↦ hb (h.inside a ha), h.chain⟩,
      by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega⟩
  obtain ⟨Q,hQ,hH,hL,hO,hC⟩ := hjoin
  have hc := List.isChain_cons_cons.mp h.chain
  have hd' := List.isChain_cons_cons.mp hc.2
  have hn := List.nodup_cons.mp h.distinct
  have hn' := List.nodup_cons.mp hn.2
  by_cases hq : Q.length % 4 = 1
  · refine pair (x := x) (y := y) (P := [u]) hb hh hd (by simp [hc.1,hd'.1]) hC
      ?_ ?_ hQ hH (by simp; omega) (by simp; omega)
    · simp at hn hn' ⊢
      tauto
    · intro a ha
      apply h.inside
      simp at ha ⊢
      tauto
  · refine pair (x := y) (y := x) (P := P) hb hh hd hd'.2 (reverse_chain hs hC)
      ?_ ?_ (by simpa using hQ) (fun a ha ↦ hH a (List.mem_reverse.mp ha))
      (by rw [List.length_reverse]; omega) (by rw [List.length_reverse]; omega)
    · rw [← List.cons_append, List.nodup_append_comm]
      exact List.nodup_cons.mpr ⟨fun h ↦ hn.1 (List.mem_cons_of_mem u h), hn'.2⟩
    · intro a ha
      apply h.inside
      simp at ha ⊢
      tauto

end LinearArboricity.Cut.Quad
