import LinearArboricity.FullStoredRun
import LinearArboricity.FullWatchPayment
import LinearArboricity.FullPayChoice

/-! A uniform choice of payments suffices for the marked output.
Every archived family is passed on to the remainder procedure. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment

open Body Scale Waiting Splitting Cycles Cycles.StageRanks Terminal.Sequence Sockets

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {σ : Spec V}
    {S T : Bag V} {W : b.Time → Bag V} {u₀ : Dir V}

def ProtectedPayment (b : Setup V) : Rule b :=
  fun c z => Protect.Intervals (b.paymentTests b.walls c) b.d 8 z.U ∧
    Protect.Intervals (payMeasures c c.saved) b.d 8 z.U

theorem protected_payments (b : Setup V) : CanPay (ProtectedPayment b) := by
  intro i s A c ha
  obtain ⟨z,_,ht,hc⟩ :=
    stage_payments_with c ha c.watch (b.guard_payment b.walls ha c)
  exact ⟨z,ht,hc⟩

theorem stored_batches (main : Detailed b σ W) (ht : b.θ ≤ 1) (hi : iota b.w ≤ b.θ/1000)
    (g : Scale.Growth 60000000 b.d) (hh : Frame.FilterReady.{u} b.d) :
    ∃ f : Run b (ListReport b) (Prime.guards b),
      ∀ i, BatchRecord (ProtectedPayment b) σ (W i) i (f.last.F i) f.A :=
  run_stored main (protected_payments b) ht hi g hh

theorem eventually_stored (h : Prime.Marked.Splits.{u}) {θ : ℝ} (ht : 0 < θ) (hu : θ ≤ 1) :
    ∃ (w : ℝ) (D : ℕ), ∀ {V : Type u} [Fintype V] (b : Setup V),
      b.θ = θ → w ≤ b.w → D ≤ b.d →
      ∀ {σ : Spec V} {S T : Bag V} {W : b.Time → Bag V} {u₀ : Dir V},
      Detailed b σ W → Series S T W → Prime.Marked.Seats σ T u₀ b.R b.o b.n →
      Small σ T ((32*iota b.w)^4*Prime.size b+100) →
      MarkedOutput σ S b.G b.A b.q b.d b.θ b.L₀ b.M₀ b.X₀ b.ks b.n := by
  obtain ⟨D,ε,K,hε,_,g⟩ := h
  obtain ⟨w,d,hh⟩ := Prime.eventually_ready.{u} D K hε ht
  obtain ⟨D',hD'⟩ := Frame.eventually_filter_ready.{u}
  refine ⟨w,max d D',?_⟩
  intro V _ b he hw hd σ S T W u₀ main series seats small
  obtain ⟨hd,hf⟩ := max_le_iff.mp hd
  have hr := hh b he hw hd
  obtain ⟨f,hm⟩ := stored_batches main (he.le.trans hu) hr.first hr.growth (hD' _ hf)
  obtain ⟨p,hp⟩ := Prime.finish_marked hr g f seats small
  exact Prime.output_marked hr p (Prime.palette_painted p series hp (fun i ↦ (hm i).paint))

end LinearArboricity.Payment
