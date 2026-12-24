import LinearArboricity.WaitingParity

/-! A rooted spanning forest of the graph of trial components. Parallel
edges and loops retain their original names. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal
open Signs

variable {V E : Type*} {g : Ends E V} {A U : Finset V} {S F : Finset E}

def OnSide (g : Ends E V) (X : V → Prop) (e : E) := X (g e false) ↔ X (g e true)

def Same (A : Finset V) (X : V → Prop) := ∀ u ∈ A, ∀ v ∈ A, X u ↔ X v

structure Spans (g : Ends E V) (S : Finset E) (A U : Finset V) (F : Finset E)
    (b : E → Bool) : Prop where
  subset : F ⊆ S
  child : ∀ e ∈ F, g e (b e) ∈ U
  parent : ∀ e ∈ F, g e (!(b e)) ∈ A ∪ U
  unique : ∀ e ∈ F, ∀ f ∈ F, g e (b e) = g f (b f) → e = f
  covers : ∀ X, Same A X → (∀ e ∈ F, OnSide g X e) →
    ∀ e ∈ S, g e false ∈ A ∪ U → g e true ∈ A ∪ U → OnSide g X e

lemma same_iff (g : Ends E V) (e : E) (X : V → Prop) (b : Bool) :
    OnSide g X e ↔ (X (g e b) ↔ X (g e (!b))) := by
  cases b <;> simp [OnSide, iff_comm]

theorem span (g : Ends E V) (S : Finset E) (A U : Finset V) (h : Disjoint A U) :
    ∃ F b, Spans g S A U F b := by
  induction U using Finset.strongInductionOn generalizing A with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with h0 | ⟨r, hr⟩
    · subst U
      refine ⟨∅, fun _ => false, empty_subset _, by simp, by simp, by simp, ?_⟩
      intro X hX _ e _ h1 h2
      exact hX _ (by simpa using h1) _ (by simpa using h2)
    by_cases hc : ∃ e ∈ S, ∃ d : Bool, g e d ∈ U ∧ g e (!d) ∈ A
    · obtain ⟨e, he, d, hy, hx⟩ := hc
      let y := g e d
      have hy' : y ∈ U := hy
      have hA : Disjoint (insert y A) (U.erase y) := by
        exact disjoint_insert_left.mpr ⟨notMem_erase _ _, h.mono_right (erase_subset _ _)⟩
      obtain ⟨F,b,t⟩ := ih (U.erase y) (erase_ssubset hy') (insert y A) hA
      have hn : e ∉ F := by
        intro hh
        have ht := t.child _ hh
        by_cases hb : b e = d
        · rw [hb] at ht
          exact (mem_erase.mp ht).1 rfl
        · have hb' : b e = !d := by
            generalize b e = i at hb ⊢
            cases d <;> cases i <;> simp_all only [not_true_eq_false, Bool.not_false, Bool.not_true]
          rw [hb'] at ht
          exact disjoint_left.mp h hx (mem_erase.mp ht).2
      let c f := if f = e then d else b f
      have heq : insert y A ∪ U.erase y = A ∪ U := by
        ext z
        by_cases hz : z = y
        · simp [hz,hy']
        · simp [hz]
      have hcy (f) (hf : f ∈ F) : c f = b f := if_neg (by rintro rfl; contradiction)
      refine ⟨insert e F,c,insert_subset he t.subset,?_,?_,?_,?_⟩
      · intro f hf
        rcases mem_insert.mp hf with rfl | hf
        · simpa [c] using hy
        · rw [hcy f hf]
          exact (mem_erase.mp (t.child f hf)).2
      · intro f hf
        rcases mem_insert.mp hf with rfl | hf
        · simpa [c] using mem_union_left U hx
        · rw [hcy f hf, ← heq]
          exact t.parent _ hf
      · intro f hf j hj heq'
        rcases mem_insert.mp hf with hf | hf <;> rcases mem_insert.mp hj with hj | hj
        · exact hf.trans hj.symm
        · subst f
          rw [hcy _ hj, show c e = d from if_pos rfl] at heq'
          exact False.elim ((mem_erase.mp (t.child _ hj)).1 heq'.symm)
        · subst j
          rw [hcy _ hf, show c e = d from if_pos rfl] at heq'
          exact False.elim ((mem_erase.mp (t.child _ hf)).1 heq')
        · rw [hcy _ hf, hcy _ hj] at heq'
          exact t.unique _ hf _ hj heq'
      · intro X hX ht
        have hs (v) (hv : v ∈ insert y A) : X v ↔ X (g e (!d)) := by
          rcases mem_insert.mp hv with rfl | hv
          · exact (same_iff _ _ _ d).mp (ht e (mem_insert_self _ _))
          · exact hX _ hv _ hx
        have hX' : Same (insert y A) X :=
          fun u hu v hv => (hs u hu).trans (hs v hv).symm
        have hh := t.covers X hX' (fun f hf => ht f (mem_insert_of_mem hf))
        rw [heq] at hh
        exact hh
    · obtain ⟨F,b,t⟩ := ih (U.erase r) (erase_ssubset hr) {r}
        (disjoint_singleton_left.mpr (notMem_erase _ _))
      have heq : {r} ∪ U.erase r = U := by rw [singleton_union, insert_erase hr]
      refine ⟨F,b,t.subset,fun e he => (mem_erase.mp (t.child _ he)).2,?_,t.unique,?_⟩
      · intro e he
        have hh := t.parent e he
        rw [heq] at hh
        exact mem_union_right _ hh
      · intro X hX ht e he h1 h2
        have hs : Same {r} X := by simp [Same]
        have hh := t.covers X hs ht e he
        rw [heq] at hh
        rcases mem_union.mp h1 with h1 | h1 <;> rcases mem_union.mp h2 with h2 | h2
        · exact hX _ h1 _ h2
        · exact False.elim (hc ⟨e,he,true,h2,h1⟩)
        · exact False.elim (hc ⟨e,he,false,h1,h2⟩)
        · exact hh h1 h2

end LinearArboricity.Terminal
