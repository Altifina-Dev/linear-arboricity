import LinearArboricity.WaitingMarginal

/-! A continuation rule gives at most two choices per position for a
passage containing a prescribed edge. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Sequence

variable {V A I : Type*} {G : SimpleGraph V} {P Q : Sequence G}
    {π : Continuation V A} {x : V → A} {i j m : ℕ}

lemma runs_same (hp : P.passage π x) (hq : Q.passage π x) (hl : P.len = Q.len)
    (hi : i < P.len) (he : P.atV i = Q.atV i) (he' : P.atV (i+1) = Q.atV (i+1)) :
    ∀ j, j ≤ P.len → P.atV j = Q.atV j := by
  have hp' : P.visible π false x 1 := fun k h h' => hp k h h'
  have hq' : Q.visible π false x 1 := fun k h h' => hq k h h'
  obtain ⟨h0,h1⟩ := first_known hp' hq' hl (show i+1 ≤ P.len from hi) he he'
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero => exact h0
    | succ k =>
      by_cases h : k = 0
      · exact h ▸ h1
      exact right (hp k (by omega) hj) (hq k (by omega) (by omega))
        (ih k (by omega) (by omega)) (ih (k-1) (by omega) (by omega))

def long (π : Continuation V A) (x : V → A) (m : ℕ) (P : Sequence G) :=
  P.len = m ∧ P.passage π x

lemma overlap [Fintype V] (π : Continuation V A) (x : V → A) (m : ℕ) (e : Sym2 V) :
    (univ.filter fun i : Codes m (long (G := G) π x m) => (rep i).hit e).card ≤ 2*m := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    let S := univ.filter fun i : Codes m (long (G := G) π x m) => (rep i).hit s(u,v)
    let T := (univ : Finset Bool) ×ˢ range m
    let W (b : Bool) := if b then v else u
    let C (z : Bool × ℕ) := S.filter fun i =>
      (rep i).atV z.2 = W z.1 ∧ (rep i).atV (z.2+1) = W (!z.1)
    have hsub : S ⊆ T.biUnion C := by
      intro i hi
      obtain ⟨k,hk,h⟩ := (mem_filter.mp hi).2
      have hh := mem_range.mpr (hk.trans_eq (rep_bad i).1)
      rcases Sym2.eq_iff.mp h with ⟨hu,hv⟩|⟨hu,hv⟩
      · exact mem_biUnion.mpr ⟨(false,k),mem_product.mpr ⟨mem_univ _,hh⟩,
          mem_filter.mpr ⟨hi,hu,hv⟩⟩
      · exact mem_biUnion.mpr ⟨(true,k),mem_product.mpr ⟨mem_univ _,hh⟩,
          mem_filter.mpr ⟨hi,hu,hv⟩⟩
    have hc (z) (hz : z ∈ T) : (C z).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro i hi j hj
      obtain ⟨hi,hi'⟩ := (mem_filter.mp hi).2
      obtain ⟨hj,hj'⟩ := (mem_filter.mp hj).2
      have h := (rep_bad i).1.trans (rep_bad j).1.symm
      have ht := (mem_range.mp (mem_product.mp hz).2).trans_eq (rep_bad i).1.symm
      exact rep_eq _ _ h (runs_same (rep_bad i).2 (rep_bad j).2 h ht
        (hi.trans hj.symm) (hi'.trans hj'.symm))
    exact (card_le_card hsub).trans (card_biUnion_le.trans
      ((sum_le_sum hc).trans (by simp [T])))

end LinearArboricity.Terminal.Sequence
