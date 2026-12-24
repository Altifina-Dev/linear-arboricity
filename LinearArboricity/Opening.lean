import LinearArboricity.Regular

/-! Opening cycles simultaneously and transferring the selected edges to the
receiver, as in the last paragraphs of §4. -/

open SimpleGraph Finset
open scoped Classical

namespace LinearArboricity

universe u w

variable {V : Type u} {W : Type w} {G H A B D : SimpleGraph V} {q : ℕ}

theorem walk_on_one_side (hd : Disjoint A.support B.support)
    {x y : V} (p : (A ⊔ B).Walk x y) (hx : x ∉ B.support) :
    ∀ e ∈ p.edges, e ∈ A.edgeSet := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have ha : A.Adj a b := ((sup_adj _ _ _ _).mp hab).resolve_right (fun h => hx ⟨_, h⟩)
    have hb : b ∉ B.support := Set.disjoint_left.mp hd ⟨a, ha.symm⟩
    intro e he
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact ha
    · exact ih hb e he

theorem acyclic_disjoint_sup (ha : A.IsAcyclic) (hb : B.IsAcyclic)
    (hd : Disjoint A.support B.support) : (A ⊔ B).IsAcyclic := by
  intro x p hp
  by_cases hx : x ∈ B.support
  · have hn : x ∉ A.support := Set.disjoint_right.mp hd hx
    have hs : ∀ q : (B ⊔ A).Walk x x, ¬ q.IsCycle := by
      intro q hq
      exact hb (q.transfer B (walk_on_one_side hd.symm q hn)) (hq.transfer _)
    rw [sup_comm] at hs
    exact hs p hp
  · exact ha (p.transfer A (walk_on_one_side hd p hx)) (hp.transfer _)

variable [Fintype V]

-- Keep neighbor sets definitionally identical to the ones in IsLinearForest.
noncomputable local instance (priority := 2500) adjDec (L : SimpleGraph V) :
    DecidableRel L.Adj := fun _ _ => Classical.propDecidable _

theorem degree_sup_of_untouched (v : V) (hv : v ∉ B.support) :
    (A ⊔ B).degree v = A.degree v := by
  apply congrArg Finset.card
  ext x
  simp only [mem_neighborFinset, sup_adj]
  exact or_iff_left (fun h => hv ⟨x, h⟩)

theorem IsLinearForest.disjoint_sup (ha : IsLinearForest A) (hb : IsLinearForest B)
    (hd : Disjoint A.support B.support) : IsLinearForest (A ⊔ B) := by
  refine ⟨acyclic_disjoint_sup ha.1 hb.1 hd, fun x => ?_⟩
  by_cases hx : x ∈ B.support
  · have hn : x ∉ A.support := Set.disjoint_right.mp hd hx
    rw [sup_comm]
    exact le_trans (degree_sup_of_untouched (A := B) x hn).le (hb.2 x)
  · exact le_trans (degree_sup_of_untouched (A := A) x hx).le (ha.2 x)

/-- D meets every cycle. There is no restriction on the number of cycles. -/
def HitsCycles (H D : SimpleGraph V) : Prop :=
  ∀ (v : V) (p : H.Walk v v), p.IsCycle → ∃ e ∈ p.edges, e ∈ D.edgeSet

theorem HitsCycles.delete (hh : HitsCycles H D) (hdeg : ∀ v, H.degree v ≤ 2) :
    IsLinearForest (H \ D) := by
  have le : H \ D ≤ H := fun _ _ h => h.1
  refine ⟨?_, ?_⟩
  case refine_2 =>
    intro v
    exact le_trans (degree_le_of_le le) (hdeg v)
  intro v p hp
  have he : ∀ e ∈ p.edges, e ∈ H.edgeSet :=
    fun _ h => edgeSet_mono le (p.edges_subset_edgeSet h)
  obtain ⟨e, he', hd⟩ := hh v (p.transfer H he) (hp.transfer _)
  rw [Walk.edges_transfer] at he'
  have := p.edges_subset_edgeSet he'
  rw [edgeSet_sdiff] at this
  exact this.2 hd

def move (F : Fin q → SimpleGraph V) (r : Fin q) (D : SimpleGraph V)
    (j : Fin q) : SimpleGraph V :=
  if j = r then F r ⊔ D else F j \ D

variable {F : Fin q → SimpleGraph V} {r : Fin q}

/-- All edge colors remain unique, even when many cycles are opened at once. -/
theorem move_partition (hle : ∀ i, F i ≤ G)
    (hu : ∀ x y, G.Adj x y → ∃! i, (F i).Adj x y)
    (hd : D ≤ G) (hr : IsLinearForest (F r ⊔ D))
    (hf : ∀ i, i ≠ r → ∀ v, (F i).degree v ≤ 2)
    (hh : ∀ i, i ≠ r → HitsCycles (F i) D) :
    Partitions G (move F r D) := by
  have hm (i) : move F r D i ≤ G := by
    unfold move
    split
    · exact sup_le (hle r) hd
    · exact fun _ _ h => hle i h.1
  refine ⟨?_, hm, fun x y => ⟨?_, fun ⟨i, hi, _⟩ => hm i hi⟩⟩
  · intro i
    unfold move
    split
    · exact hr
    · rename_i h
      exact (hh i h).delete (hf i h)
  intro h
  by_cases hx : D.Adj x y
  · refine ⟨r, by simp [move, hx], ?_⟩
    intro i hi
    by_contra hn
    simp [move, hn, hx] at hi
  · have he (i) : (move F r D i).Adj x y ↔ (F i).Adj x y := by
      by_cases hi : i = r <;> simp [move, hi, hx]
    simp_rw [he]
    exact hu x y h

end LinearArboricity
