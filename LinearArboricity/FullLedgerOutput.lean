import LinearArboricity.FullLedgerPalette

/-! All old edges, the receiver and its initial matching, the cycle lists,
and a separate color for every detached edge in a class. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment

open Body Scale Waiting Splitting Cycles Cycles.StageRanks Terminal.Sequence Sockets

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {σ : Spec V}
    {S T : Bag V} {W : b.Time → Bag V} {u₀ : Dir V}

namespace Prime

variable {K ε : ℝ} {D : ℕ} {f : Run b (ListReport b) (guards b)}

theorem output_marked (h : Ready D ε K b) (p : Pass f K)
    (hp : ∃ B, Sockets.Painted σ S (palette p) B ∧ B (index b none) = ∅) :
    MarkedOutput σ S b.G b.A b.q b.d b.θ b.L₀ b.M₀ b.X₀ b.ks b.n := by
  have hh := reports h p
  unfold ListReport at hh
  choose B T hB hT hG using hh
  refine ⟨palette p,index b none,p.Z,coloring p,?_,hp,?_,?_⟩
  · rw [receiver_eq]
    exact (b.ready.history.final.2.2.2.trans f.last.grows).trans p.mono
  · rw [receiver_eq]
    exact exterior h p
  · intro n C ix
    choose L k t hg using (fun j ↦ select_cycle (B := B) (T := T) p hG (ix.inColor j))
    refine ⟨L,k,t,f.last.remaining,fun j ↦ (hg j).sub,
      fun j hj ↦ ((hg j).rest (mem_filter.mp hj).2).1,
      f.last.fit,?_,?_,grant_lengths hg⟩
    · intro i v
      rw [← Nat.cast_sum]
      exact (Nat.cast_le.mpr (grant_incidence hg ix (coloring p) i v)).trans (hB i v)
    · intro i v
      exact (Nat.cast_le.mpr (grant_windows hg ix (coloring p) i v)).trans (hT i v)

end Prime

theorem eventually_marked (h : Prime.Marked.Splits.{u}) {θ : ℝ} (ht : 0 < θ) (hu : θ ≤ 1) :
    ∃ (w : ℝ) (D : ℕ), ∀ {V : Type u} [Fintype V] (b : Setup V),
      b.θ = θ → w ≤ b.w → D ≤ b.d →
      ∀ {σ : Spec V} {S T : Bag V} {W : b.Time → Bag V} {u₀ : Dir V},
      MarkedMain b σ W → Series S T W → Prime.Marked.Seats σ T u₀ b.R b.o b.n →
      Small σ T ((32*iota b.w)^4*Prime.size b+100) →
      MarkedOutput σ S b.G b.A b.q b.d b.θ b.L₀ b.M₀ b.X₀ b.ks b.n := by
  obtain ⟨D,ε,K,hε,_,g⟩ := h
  obtain ⟨w,d,hh⟩ := Prime.eventually_ready.{u} D K hε ht
  refine ⟨w,d,?_⟩
  intro V _ b he hw hd σ S T W u₀ main series seats small
  have hr := hh b he hw hd
  obtain ⟨f,hf⟩ := marked_run main (reassemble b (he.le.trans hu) hr.first hr.growth hr.adequate)
  obtain ⟨p,hp⟩ := Prime.finish_marked hr g f seats small
  exact Prime.output_marked hr p (Prime.palette_painted p series hp hf)

end LinearArboricity.Payment
