import LinearArboricity.PaymentSplit

/-! Exact edge counts in a stage. One copy of each original edge
appears in precisely one of the receiver, the unprocessed real
groups, the unused expander graphs, or a completed color. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {G H L M J W : SimpleGraph V}
    {d n i k : ℕ} {ks : List ℕ} {F : I → SimpleGraph V} {e : Sym2 V} {x y : V}

noncomputable def count (J : SimpleGraph V) (e : Sym2 V) := tick (e ∈ J.edgeSet)

section
omit [Fintype V] [Fintype I]

lemma count_le (J : SimpleGraph V) (e : Sym2 V) : count J e ≤ 1 := by
  unfold count tick
  split <;> decide

lemma count_eq : count J e = 1 ↔ e ∈ J.edgeSet := by simp [count,tick]

lemma count_zero : count J e = 0 ↔ e ∉ J.edgeSet := by simp [count,tick]

lemma count_sub (h : J ≤ H) (e : Sym2 V) : count J e ≤ count H e := by
  by_cases he : e ∈ J.edgeSet
  · rw [count_eq.mpr (edgeSet_mono h he)]
    exact count_le _ _
  · rw [count_zero.mpr he]; exact Nat.zero_le _

lemma count_split (h : J ≤ H) (e : Sym2 V) :
    count (H \ J) e + count J e = count H e := by
  by_cases he : e ∈ J.edgeSet
  · simp [count,tick,he,edgeSet_mono h he]
  · simp [count,tick,he]

lemma count_sup (h : count J e + count H e ≤ 1) :
    count (J ⊔ H) e = count J e + count H e := by
  by_cases he : e ∈ J.edgeSet
  · rw [count_eq.mpr he] at h
    have hh := count_zero.mp (show count H e = 0 by omega)
    simp [count,tick,he,hh]
  · simp [count,tick,he]

end

omit [Fintype V] in
lemma count_here (F : I → SimpleGraph V) (i : I) (e : Sym2 V) :
    count (F i) e ≤ ∑ j, count (F j) e :=
  single_le_sum (f := fun j => count (F j) e) (fun _ _ => Nat.zero_le _) (mem_univ i)

omit [Fintype V] in
lemma count_join (F : I → SimpleGraph V) (e : Sym2 V) :
    count (joined F univ) e = 1 ↔ ∃ j, e ∈ (F j).edgeSet := by
  obtain ⟨x,y,rfl⟩ : ∃ x y, e = s(x,y) := Sym2.inductionOn e fun x y => ⟨x,y,rfl⟩
  simp [count_eq,joined]

omit [Fintype V] in
lemma joined_exact (h : ∑ j, count (F j) e ≤ 1) :
    count (joined F univ) e = ∑ j, count (F j) e := by
  by_cases he : ∃ j, e ∈ (F j).edgeSet
  · rw [(count_join F e).mpr he]
    obtain ⟨j,hj⟩ := he
    exact le_antisymm ((count_eq.mpr hj).symm.le.trans (count_here F j e)) h
  · have hh := mt (count_join F e).mp he
    have hz : ∀ j, count (F j) e = 0 := fun j => count_zero.mpr (fun hj => he ⟨j,hj⟩)
    simp_rw [hz, sum_const_zero]
    have := count_le (joined F univ) e
    omega

omit [Fintype V] in
lemma apart_exact (ha : Apart F univ) (e : Sym2 V) :
    count (joined F univ) e = ∑ j, count (F j) e := by
  apply joined_exact
  obtain ⟨x,y,rfl⟩ : ∃ x y, e = s(x,y) := Sym2.inductionOn e fun x y => ⟨x,y,rfl⟩
  have hh : (univ.filter fun j => (F j).Adj x y).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    exact ha i (mem_univ _) j (mem_univ _) x y (mem_filter.mp hi).2 (mem_filter.mp hj).2
  rw [card_filter] at hh
  simpa [count,tick] using hh

lemma degree_sum (F : I → SimpleGraph V) (x : V) :
    (joined F univ).degree x ≤ ∑ j, (F j).degree x := by
  have he : (joined F univ).neighborFinset x = univ.biUnion (fun j => (F j).neighborFinset x) := by
    ext y; simp [joined]
  rw [← card_neighborFinset_eq_degree,he]
  exact card_biUnion_le

lemma degree_sup (G H : SimpleGraph V) (v : V) :
    (G ⊔ H).degree v ≤ G.degree v + H.degree v := by
  have he : (G ⊔ H).neighborFinset v = G.neighborFinset v ∪ H.neighborFinset v := by
    ext; simp
  rw [← card_neighborFinset_eq_degree,he]
  exact card_union_le _ _

abbrev Colors (V : Type u) (ks : List ℕ) :=
  (j : Fin ks.length) → Fin (ks.get j) → SimpleGraph V

def prior (ks : List ℕ) (n : ℕ) := univ.filter (fun j : Fin ks.length => j.val < n)

lemma prior_step (j : Fin ks.length) : prior ks (j.val+1) = insert j (prior ks j.val) := by
  ext l
  simp only [prior,mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff]
  omega

noncomputable def processed (C : Colors V ks) (i : ℕ) (e : Sym2 V) :=
  ∑ j ∈ prior ks i, ∑ c, count (C j c) e

variable {C : Colors V ks} {A : Fin ks.length → SimpleGraph V} {j : Fin ks.length}

omit [Fintype V] in
lemma processed_next (C : Colors V ks) (j : Fin ks.length) (F : Fin (ks.get j) → SimpleGraph V)
    (e : Sym2 V) :
    processed (Function.update C j F) (j.val+1) e = processed C j.val e +
      ∑ c, count (F c) e := by
  unfold processed
  rw [prior_step,sum_insert (by simp [prior]), Function.update_self,add_comm]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  have hn : l ≠ j := by
    intro he
    subst l
    exact (Nat.lt_irrefl _) (mem_filter.mp hl).2
  rw [Function.update_of_ne hn]

structure Ledger (G H W : SimpleGraph V) (A : Fin ks.length → SimpleGraph V)
    (F : I → SimpleGraph V) (C : Colors V ks) (i : ℕ) : Prop where
  cover : ∀ e, count G e = count H e + count W e +
    (∑ j ∈ pending ks i, count (A j) e) + (∑ l, count (F l) e) + processed C i e
  degree : ∀ j ∈ prior ks i, ∀ c v, (C j c).degree v ≤ 2

lemma Ledger.stage (h : Ledger G H W A F C j.val) (e : Sym2 V) :
    count G e = count H e + count (A j) e + count W e +
    (∑ l ∈ pending ks (j.val+1), count (A l) e) + (∑ l, count (F l) e) +
    processed C j.val e := by
  rw [h.cover, pending_step, sum_insert (by simp [pending])]
  omega

end LinearArboricity.Payment
