import LinearArboricity.FullExactRun
import LinearArboricity.FullLedgerOutput

/-! Using the strictly filtered choices at every stage in the
unmarked and marked constructions, including their remainder steps.
In the marked run each batch retains the distribution of its socket
names and a witness to the triple selection for that same batch. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment

open Body Scale Waiting Splitting Cycles Cycles.StageRanks Terminal.Sequence Sockets

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {σ : Spec V}
    {S T : Bag V} {W : b.Time → Bag V} {u₀ : Dir V}

def ExactMarkedReport (b : Setup V) (σ : Spec V) (W : b.Time → Bag V) : Result b :=
  fun i F Y ↦ ExactReport b i F Y ∧ ∃ R, Painted σ (W i) F R

lemma marked_reassemble_exact
    (h : Reassembles b (fun _ _ _ c ↦ ExitReady c) (ExactReport b)) :
    Reassembles b (fun i _ _ c ↦ ExitReady c ∧ Placed σ (W i) c) (ExactMarkedReport b σ W) := by
  intro i s A c hc
  obtain ⟨U,hu,k⟩ := h i s A c hc.1
  refine ⟨U,hu,fun z ↦ ?_⟩
  obtain ⟨J,B,hj,hl,hr⟩ := k z
  exact ⟨J,B,hj,hl,hr.size,fun Y hy hd ↦ ⟨hr.stable Y hy hd,hc.2.painted hj⟩⟩

lemma marked_run_exact (main : MarkedMain b σ W)
    (h : Reassembles b (fun _ _ _ c ↦ ExitReady c) (ExactReport b)) :
    ∃ f : Run b (ListReport b) (Prime.guards b),
      ∀ i, ExactStage b i (f.last.F i) ∧ ∃ R, Painted σ (W i) (f.last.F i) R := by
  obtain ⟨f⟩ := run main (marked_reassemble_exact h) (Prime.guard_size b)
  have ha : Archive (ListReport b) (Prime.guards b) f.last f.A :=
    ⟨f.guard.size,f.guard.overlap,f.guard.base,f.guard.fixed,
      fun i hi Y hy hl ↦ (f.guard.reports i hi Y hy hl).1.1⟩
  refine ⟨⟨f.last,f.A,ha,f.slack⟩,fun i ↦ ?_⟩
  have hh : Loss f.last.X f.last.X f.A (iota b.w / 2) := by
    intro Y _
    simp only [sdiff_self,bot_eq_empty,inter_empty,card_empty,Nat.cast_zero]
    have := b.scales.iota_pos
    positivity
  have hi := f.reports (Subset.refl _) hh i
  exact ⟨hi.1.2,hi.2⟩

theorem eventually_output_exact (h : Prime.Splits.{u}) {θ : ℝ} (ht : 0 < θ) (hu : θ ≤ 1) :
    ∃ (W : ℝ) (D : ℕ), ∀ {V : Type u} [Fintype V] (b : Setup V),
      b.θ = θ → W ≤ b.w → D ≤ b.d → MainSplit b →
      StageOutput b.G b.A b.q b.d b.θ b.L₀ b.M₀ b.X₀ b.ks b.n := by
  obtain ⟨D,ε,K,hε,_,g⟩ := h
  obtain ⟨W,d,hh⟩ := Prime.eventually_ready.{u} D K hε ht
  obtain ⟨D',hD'⟩ := Frame.eventually_filter_ready.{u}
  refine ⟨W,max d D',?_⟩
  intro V _ b he hw hd main
  obtain ⟨hd,hf⟩ := max_le_iff.mp hd
  have hr := hh b he hw hd
  obtain ⟨f,_⟩ := stages_exact (Prime.guard_size b) main (he.le.trans hu) hr.first hr.growth (hD' _ hf)
  obtain ⟨p⟩ := Prime.finish hr g f
  exact Prime.output hr p

theorem eventually_marked_exact (h : Prime.Marked.Splits.{u}) {θ : ℝ} (ht : 0 < θ) (hu : θ ≤ 1) :
    ∃ (w : ℝ) (D : ℕ), ∀ {V : Type u} [Fintype V] (b : Setup V),
      b.θ = θ → w ≤ b.w → D ≤ b.d →
      ∀ {σ : Spec V} {S T : Bag V} {W : b.Time → Bag V} {u₀ : Dir V},
      MarkedMain b σ W → Series S T W → Prime.Marked.Seats σ T u₀ b.R b.o b.n →
      Small σ T ((32*iota b.w)^4*Prime.size b+100) →
      MarkedOutput σ S b.G b.A b.q b.d b.θ b.L₀ b.M₀ b.X₀ b.ks b.n := by
  obtain ⟨D,ε,K,hε,_,g⟩ := h
  obtain ⟨w,d,hh⟩ := Prime.eventually_ready.{u} D K hε ht
  obtain ⟨D',hD'⟩ := Frame.eventually_filter_ready.{u}
  refine ⟨w,max d D',?_⟩
  intro V _ b he hw hd σ S T W u₀ main series seats small
  obtain ⟨hd,hf⟩ := max_le_iff.mp hd
  have hr := hh b he hw hd
  obtain ⟨f,hm⟩ := marked_run_exact main
    (reassemble_exact b (he.le.trans hu) hr.first hr.growth (hD' _ hf))
  obtain ⟨p,hp⟩ := Prime.finish_marked hr g f seats small
  exact Prime.output_marked hr p (Prime.palette_painted p series hp (fun i ↦ (hm i).2))

end LinearArboricity.Payment
