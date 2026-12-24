import LinearArboricity.FullWatchPayment

/-! Every window of real edges survives payment and joining. The next
batch is inserted by extending its real graph, with every earlier color
left unchanged. A proper segment of a cycle is included as a path. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Payment

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {G H : SimpleGraph V}
    {l n : ℕ} {v u : V} {X : Finset V}
    {A W : Finset (Finset V)} {b : Setup V} {i : b.Time} {s : Position b i.val}
    {c : ColorsAt b i s A}

namespace WindowSets

omit [Fintype V] in
lemma support_mono (h : G ≤ H) (p : G.Walk v u) :
    (p.mapLe h).support = p.support := by
  induction p with
  | nil => rfl
  | cons _ p ih =>
    rw [Walk.support_cons]
    exact congrArg (List.cons _) ih

omit [Fintype V] in
lemma Window.mono (hw : Window G l X) (h : G ≤ H) : Window H l X := by
  obtain ⟨_,_,p,hp,rfl,rfl⟩ := hw
  exact ⟨_,_,p.mapLe h,hp.mapLe h,Walk.length_map _ _,by rw [support_mono]⟩

omit [Fintype V] in
lemma cycle_segment {p : G.Walk v u} {q : G.Walk u v}
    (hc : (p.append q).IsCycle) (hl : p.length = l) (ht : l < (p.append q).length) :
    Window G l p.support.toFinset := by
  rw [Walk.length_append] at ht
  have hn : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  exact ⟨_,_,p,hc.isPath_of_append_left hn,hl,rfl⟩

theorem family_mono {F L : I → SimpleGraph V} (h : ∀ i, F i ≤ L i) :
    family F l ⊆ family L l := by
  intro X hx
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,
    Window.mono (mem_filter.mp hx).2 (h i)⟩⟩

end WindowSets

noncomputable def Position.windows (p : Position b n) :=
  (prior b.ks n).biUnion fun j => WindowSets.family (p.F j) (window b.d)

namespace Joins

variable {z : Moves c W} {J : b.BodyID → b.Batch i} (h : Joins z J)

lemma old_batch (j : b.Time) (hj : j ∈ prior b.ks i.val) : h.next.F j = s.F j := by
  have hn : j ≠ i := fun e => (ne_of_lt (mem_filter.mp hj).2) (congrArg Fin.val e)
  exact Function.update_of_ne hn _ _

lemma real_sub (k : b.Ink i) : c.F k ≤ h.next.F i k := by
  change c.F k ≤ Function.update s.F i (filled c.F J) i k
  rw [Function.update_self]
  exact le_sup_left

theorem retain : b.paymentWindows c ⊆ h.next.windows := by
  intro X hx
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    refine mem_biUnion.mpr ⟨j,?_,?_⟩
    · rw [prior_step]
      exact mem_insert_of_mem hj
    · rw [h.old_batch j hj]
      exact hx
  · refine mem_biUnion.mpr ⟨i,?_,WindowSets.family_mono h.real_sub hx⟩
    rw [prior_step]
    exact mem_insert_self _ _

theorem retain_old : s.windows ⊆ h.next.windows :=
  (show s.windows ⊆ b.paymentWindows c from subset_union_left).trans h.retain

theorem retain_current : WindowSets.family c.F (window b.d) ⊆ h.next.windows :=
  (show WindowSets.family c.F (window b.d) ⊆ b.paymentWindows c from
    subset_union_right).trans h.retain

end Joins
end LinearArboricity.Payment
