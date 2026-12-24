import LinearArboricity.Representatives
import LinearArboricity.Recolor

/-! Move the selected candidates to the receiver. The induction records
the colors lost at each cluster and the untouched vertices needed later. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cluster

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {d q : ℕ} {θ γ ρ : ℝ}
  {S R : Finset (Pair V)} {D : Pair V → Finset V} {s : Pair V → ℕ}
  {M : Pair V → V → Finset V} {P : Pair V} {F B : Fin q → SimpleGraph V} {r : Fin q}
  {T : Finset (Candidate V q)} {e f : Candidate V q}


theorem Remaining.inPart (he : Remaining G S d D M R F r e)
    (a : AfterExchanges G S d θ γ D s M R F r) (hs : Selection G d θ (θ / 2) ρ S) :
    e.leaf ∈ e.part.1 := (hs.part _ (he.part_mem a)).subset (he.core a)

theorem Remaining.not_other (he : Remaining G S d D M R F r e)
    (a : AfterExchanges G S d θ γ D s M R F r) (hs : Selection G d θ (θ / 2) ρ S)
    (hP : P ∈ S) (hne : e.part ≠ P) : e.leaf ∉ P.1 :=
  disjoint_left.mp (hs.disjoint (he.part_mem a) hP hne) (he.inPart a hs)

theorem Chosen.no_touch (ht : Chosen G S d D M R F r T)
    (a : AfterExchanges G S d θ γ D s M R F r) (hs : Selection G d θ (θ / 2) ρ S)
    (he : e ∈ T) (hf : f ∈ T) (hne : e ≠ f) :
    e.leaf ≠ f.leaf ∧ e.leaf ≠ f.center ∧ e.center ≠ f.leaf ∧ e.center ≠ f.center := by
  have h := ht.apart he hf hne
  have E := ht.good e he
  have L := ht.good f hf
  refine ⟨?_, ?_, ?_, fun c => h (.inl c)⟩
  · intro l
    by_cases hpart : e.part = f.part
    · exact h (.inr ⟨hpart, .inr l⟩)
    exact E.not_other a hs (L.part_mem a) hpart (l.symm ▸ L.inPart a hs)
  · intro h'
    exact mem_free.mp (L.center a) _ (E.part_mem a) (h' ▸ E.inPart a hs)
  · intro h'
    exact mem_free.mp (E.center a) _ (L.part_mem a) (h'.symm ▸ L.inPart a hs)

structure Moved (G : SimpleGraph V) (S : Finset (Pair V))
    (F B : Fin q → SimpleGraph V) (r : Fin q) (T : Finset (Candidate V q)) : Prop where
  partition : Partitions (exterior G S) B
  off : ∀ x, (∀ e ∈ T, x ≠ e.leaf ∧ x ≠ e.center) →
    ∀ i y, (B i).Adj x y ↔ (F i).Adj x y
  increase : ∀ P ∈ S, ∀ i, cutSize (B i) P.1 ≤ cutSize (F i) P.1 + GroupSize T P
  old : ∀ P ∈ S, ∀ i, i ≠ r → (∀ e ∈ T, e.part = P → e.color ≠ i) →
    cutSize (B i) P.1 = cutSize (F i) P.1
  changed : ∀ e ∈ T, cutSize (B e.color) e.part.1 + 1 = cutSize (F e.color) e.part.1

theorem Moved.degree (h : Moved G S F B r T) (x : V)
    (hx : ∀ e ∈ T, x ≠ e.leaf ∧ x ≠ e.center) (i : Fin q) :
    (B i).degree x = (F i).degree x := by
  apply congrArg Finset.card
  ext y
  simp [h.off x hx i y]

theorem Chosen.move (ht : Chosen G S d D M R F r T)
    (a : AfterExchanges G S d θ γ D s M R F r) (hs : Selection G d θ (θ / 2) ρ S) :
    ∃ B, Moved G S F B r T := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨F, a.partition, fun _ _ _ _ => Iff.rfl, fun _ _ _ => Nat.le_add_right _ _,
      fun _ _ _ _ _ => rfl, fun _ h => (notMem_empty _ h).elim⟩
  | @insert e T hnot ih =>
    have sub : T ⊆ insert e T := subset_insert _ _
    have ht' : Chosen G S d D M R F r T :=
      ⟨fun f hf => ht.good f (sub hf), fun _ hf _ hg => ht.apart (sub hf) (sub hg)⟩
    obtain ⟨B, hb⟩ := ih ht'
    have hmem := mem_insert_self e T
    have h := ht.good e hmem
    have hn (f) (hf : f ∈ T) : e ≠ f := fun eq => hnot (eq.symm ▸ hf)
    have dis (f) (hf : f ∈ T) := ht.no_touch a hs hmem (sub hf) (hn f hf)
    have hl : ∀ f ∈ T, e.leaf ≠ f.leaf ∧ e.leaf ≠ f.center :=
      fun f hf => ⟨(dis f hf).1, (dis f hf).2.1⟩
    have hw : ∀ f ∈ T, e.center ≠ f.leaf ∧ e.center ≠ f.center :=
      fun f hf => (dis f hf).2.2
    have hadj := (hb.off _ hl _ _).mpr h.adj
    have hp := hb.partition.recolor (a.partition.2.1 _ h.adj)
      ((hb.degree _ hl r).trans h.isolated) ((hb.degree _ hw r).le.trans h.available)
    let B' := recolor B r e.leaf e.center
    have unchanged (P : Pair V) (hP : P ∈ S) (ne : e.part ≠ P) (i : Fin q) :
        cutSize (B' i) P.1 = cutSize (B i) P.1 := by
      refine cutSize_congr fun x hx y _ => recolor_off ?_ ?_ i y
      · exact fun eq => h.not_other a hs hP ne (eq ▸ hx)
      · exact fun eq => mem_free.mp (h.center a) P hP (eq ▸ hx)
    have hune (f) (hf : f ∈ T) (eq : f.part = e.part) : e.color ≠ f.color :=
      fun c => ht.apart hmem (sub hf) (hn f hf) (.inr ⟨eq.symm, .inl c⟩)
    have hx := h.inPart a hs
    have hw' := mem_free.mp (h.center a) _ (h.part_mem a)
    refine ⟨B', hp, ?_, ?_, ?_, ?_⟩
    · intro x hx' i y
      exact (recolor_off (hx' e hmem).1 (hx' e hmem).2 i y).trans
        (hb.off x (fun f hf => hx' f (sub hf)) i y)
    · intro P hP i
      have hi := hb.increase P hP i
      by_cases eq : e.part = P
      · subst P
        have hle : cutSize (B' i) e.part.1 ≤ cutSize (B i) e.part.1 + 1 :=
          cutSize_recolor_le hx hw' i
        have he : GroupSize (insert e T) e.part = GroupSize T e.part + 1 := by
          simp [GroupSize, filter_insert, hnot]
        rw [he]
        omega
      · have he : GroupSize (insert e T) P = GroupSize T P := by
          simp [GroupSize, filter_insert, eq]
        rw [unchanged P hP eq, he]
        exact hi
    · intro P hP i hir ho
      refine Eq.trans ?_ (hb.old P hP i hir fun f hf => ho f (sub hf))
      by_cases eq : e.part = P
      · exact congrArg (fun L => cutSize L P.1) (hb.partition.recolor_other hadj hir
          (ho e hmem eq).symm)
      · exact unchanged P hP eq i
    · intro f hf
      rcases mem_insert.mp hf with rfl | hf
      · have ho := hb.old _ (h.part_mem a) _ h.useful
          (fun f hf he => (hune f hf he).symm)
        unfold B'
        rw [recolor_old h.useful, ← cutSize_eraseEdge hx hw' hadj, ho]
      · suffices cutSize (B' f.color) f.part.1 = cutSize (B f.color) f.part.1 by
          rw [this, hb.changed f hf]
        have hf' := ht'.good f hf
        by_cases he : e.part = f.part
        · exact congrArg (fun L => cutSize L f.part.1)
            (hb.partition.recolor_other hadj hf'.useful (hune f hf he.symm).symm)
        · exact unchanged _ (hf'.part_mem a) he _

end LinearArboricity.Cluster
