import LinearArboricity.HistoryEdges

/-! Real-edge accounting for simultaneous splits. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel
open Splitting Transfer

universe u

variable {V I : Type u} [Fintype V] [Fintype I] {G L N : SimpleGraph V}
    {d : ℕ} {P : Finset (Sym2 V)} {B : Finset ↥P}
    {T : I → Finset (Sym2 V)} {Y : I × Bool → Finset (Sym2 V)}

theorem added (h : Eligible G N P d) (L : SimpleGraph V) (B : Finset ↥P)
    (e : Sym2 V) :
    e ∈ (enlarge L N B ⊔ remain N B).edgeSet ↔
      e ∈ (L ⊔ N).edgeSet ∨ e ∈ B.image Subtype.val := by
  rw [h.expand L B,edgeSet_sup,Set.mem_union,
    Cycles.mem_joins (h.diag B),edgeSet_sup,Set.mem_union]
  have he : (∃ i : ↥B, i ∈ univ ∧ Transfer.pick B i = e) ↔ e ∈ B.image Subtype.val := by
    constructor
    · rintro ⟨i,_,hi⟩
      exact mem_image.mpr ⟨i.val,i.property,hi⟩
    · intro he
      obtain ⟨i,hi,he⟩ := mem_image.mp he
      exact ⟨⟨i,hi⟩,mem_univ _,he⟩
  rw [he]
  tauto

noncomputable def ledger (T : I → Finset (Sym2 V)) (e : Sym2 V) :=
  ∑ i, tick (e ∈ T i)

def Exclusive (T : I → Finset (Sym2 V)) := ∀ i j e, e ∈ T i → e ∈ T j → i = j

omit [Fintype V] in
theorem Exclusive.one (h : Exclusive T) (e : Sym2 V) (i : I) (he : e ∈ T i) :
    ledger T e = 1 := by
  rw [ledger,Fintype.sum_eq_single i]
  · simp [tick,he]
  · intro j hj
    have hh : e ∉ T j := fun hz => hj (h _ _ e hz he)
    simp [tick,hh]

open Balance

omit [Fintype V] in
theorem ledger_branch {M : Finset (Sym2 V)}
    (h : ∀ i, Divide (T i \ M) (fun b => Y (i,b))) (e : Sym2 V) :
    ledger Y e = if e ∈ M then 0 else ledger T e := by
  rw [ledger,Fintype.sum_prod_type,ledger]
  by_cases hm : e ∈ M
  · rw [if_pos hm]
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro b _
    have hh : e ∉ Y (i,b) := fun hz => (mem_sdiff.mp ((h i e b).mp hz).1).2 hm
    simp [tick,hh]
  rw [if_neg hm]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  by_cases hx : e ∈ Y (i,true)
  · have hc : e ∈ T i ∧ e ∉ Y (i,false) := by simpa [hm] using (h i e true).mp hx
    simp [tick,hx,hc]
  have hc : e ∈ Y (i,false) ↔ e ∈ T i := by simpa [hm,hx] using h i e false
  simp [tick,hx,hc]

theorem balance (h : Eligible G N P d) (hp : ∀ e ∈ P, ∃ i, e ∈ T i)
    (hu : Exclusive T) (ht : ∀ i, ∀ e ∈ T i, e ∉ (L ⊔ N).edgeSet)
    (hd : ∀ i, Divide (T i \ B.image Subtype.val) (fun b => Y (i,b))) (e : Sym2 V) :
    tick (e ∈ (L ⊔ N).edgeSet) + ledger T e =
    tick (e ∈ (enlarge L N B ⊔ remain N B).edgeSet) + ledger Y e := by
  rw [added h,ledger_branch hd]
  by_cases hm : e ∈ B.image Subtype.val
  · obtain ⟨i,hi⟩ := hp e (by obtain ⟨a,_,rfl⟩ := mem_image.mp hm; exact a.property)
    rw [hu.one e i hi]
    simpa [tick,hm] using ht i e hi
  simp [hm]

end LinearArboricity.Channel
