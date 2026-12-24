import LinearArboricity.FullLedgerFit

/-! The palette bijection distributes the remaining sockets and all stage
sockets. Its receiver slot is empty. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment

open Body Scale Waiting Splitting Cycles Cycles.StageRanks Terminal.Sequence Sockets

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {σ : Spec V}
    {S T : Bag V} {W : b.Time → Bag V} {u₀ : Dir V}

namespace Prime

variable {K : ℝ} {f : Run b (ListReport b) (guards b)}

def names (R : Fin b.n → Bag V) (Y : ∀ i, b.Ink i → Bag V) : Slots b → Bag V
  | none => ∅
  | some (.inl j) => R j
  | some (.inr ⟨i,j⟩) => Y i j

lemma all_names {R : Fin b.n → Bag V} {Y : ∀ i, b.Ink i → Bag V}
    (h : Series S T W) (hr : Distribution T R) (hy : ∀ i, Distribution (W i) (Y i)) :
    Distribution S (names R Y) := by
  refine ⟨?_,fun e he ↦ ?_⟩
  · rintro (_| (j|⟨i,j⟩))
    · exact empty_subset _
    · exact (hr.sub j).trans (h.sub none)
    · exact ((hy i).sub j).trans (h.sub (some i))
  obtain ⟨l,hl,hu⟩ := h.once e he
  cases l with
  | none =>
    obtain ⟨j,hj,hj'⟩ := hr.once e hl
    refine ⟨some (.inl j),hj,?_⟩
    rintro (_| (k|⟨i,k⟩)) hk
    · exact (notMem_empty e hk).elim
    · rw [hj' k hk]
    · exact (Option.noConfusion (hu (some i) ((hy i).sub k hk)))
  | some i =>
    obtain ⟨j,hj,hj'⟩ := (hy i).once e hl
    refine ⟨some (.inr ⟨i,j⟩),hj,?_⟩
    rintro (_| (k|⟨l,k⟩)) hk
    · exact (notMem_empty e hk).elim
    · exact (Option.noConfusion (hu none (hr.sub k hk)))
    · have hli : l = i := Option.some.inj (hu (some l) ((hy l).sub k hk))
      subst l
      rw [hj' k hk]

lemma palette_painted (p : Pass f K) (h : Series S T W)
    (ht : ∃ R, Sockets.Painted σ T p.F R)
    (hw : ∀ i, ∃ Y, Sockets.Painted σ (W i) (f.last.F i) Y) :
    ∃ B, Sockets.Painted σ S (palette p) B ∧ B (index b none) = ∅ := by
  obtain ⟨R,hr⟩ := ht
  choose Y hy using hw
  have hd := all_names h hr.toDistribution (fun i ↦ (hy i).toDistribution)
  have he (j : Slots b) : Separate σ (names R Y j) := by
    rcases j with _ | (l|⟨i,l⟩)
    · intro c
      simp [names,col]
    · exact hr.separate l
    · exact (hy i).separate l
  have hs (j : Slots b) (v : V) :
      (graph p j).degree v + (row σ (names R Y j) v).card ≤ 2 := by
    rcases j with _ | (l|⟨i,l⟩)
    · have hrow : (row σ (names R Y none) v).card = 0 := by simp [names,row]
      rw [hrow,Nat.add_zero]
      exact p.receiver.linear.2 v
    · exact hr.space l v
    · exact (hy i).space l v
  exact ⟨_,⟨hd.reindex (index b).symm,fun i ↦ he ((index b).symm i),
    fun i ↦ hs ((index b).symm i)⟩,by simp [names]⟩

end Prime
end LinearArboricity.Payment
