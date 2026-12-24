import LinearArboricity.PaymentPalette
import LinearArboricity.PaymentVolume

/-! Composition through §12.2. The hypotheses are exactly the
unprimed stage split with exit controls, and a primed split of
dyadic cost. No end-of-stage assumptions are required. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment

open Body Scale Waiting Splitting Cycles Cycles.StageRanks Terminal.Sequence

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {n q : ℕ}
    {X Z : Finset V} {H G : SimpleGraph V} {C L : Fin n → SimpleGraph V}
    {k : Fin n → Kind} {t : Fin n → b.Time}
    {B : b.Time → Edges V} {T : b.Time → Tickets V}
    {F : Fin q → SimpleGraph V} {r : Fin q}

namespace Prime

variable {K ε : ℝ} {D : ℕ} {f : Run b (ListReport b) (guards b)}

lemma select_cycle (p : Pass f K)
    (h : ∀ i : b.Time, ∀ k v (w : (f.last.F i k).Walk v v), w.IsCycle →
      ∃ (E : Edges V) (l : Kind), Offer b p.Z (B i) (T i) w.edges.toFinset E l)
    (hc : InColor (palette p) (index b none) G) :
    ∃ (L : SimpleGraph V) (k : Kind) (t : b.Time), Grant b p.Z f.last.remaining B T G L k t := by
  obtain ⟨j,hj,hw⟩ := hc
  obtain ⟨y,rfl⟩ := (index b).surjective j
  have he : palette p (index b y) = graph p y := by
    simp [palette]
  rw [he] at hw
  rcases y with _ | (l|⟨i,l⟩)
  · exact (hj rfl).elim
  · obtain ⟨x,w,hc,he⟩ := hw
    have hu : G.edgeFinset = w.edges.toFinset := by
      ext e
      rw [mem_edgeFinset,List.mem_toFinset,he]
      rfl
    exact ⟨G,_,_,from_quality (p.quality l) (remainder_sub p l) hc hu⟩
  · obtain ⟨x,w,hc,he⟩ := hw
    have hu : G.edgeFinset = w.edges.toFinset := by
      ext e
      rw [mem_edgeFinset,List.mem_toFinset,he]
      rfl
    obtain ⟨E,k,hk⟩ := h i l x w hc
    rw [← hu] at hk
    obtain ⟨L,hL⟩ := from_offer (H := f.last.remaining) (B := B) (T := T) (i := i) hk
    exact ⟨L,k,i,hL⟩

theorem output (h : Ready D ε K b) (p : Pass f K) :
    StageOutput b.G b.A b.q b.d b.θ b.L₀ b.M₀ b.X₀ b.ks b.n := by
  have hh := reports h p
  unfold ListReport at hh
  choose B T hB hT hG using hh
  refine ⟨palette p,index b none,p.Z,coloring p,?_,?_⟩
  · rw [receiver_eq]
    exact exterior h p
  · intro n C ix
    choose L k t hg using (fun j => select_cycle (B := B) (T := T) p hG (ix.inColor j))
    refine ⟨L,k,t,f.last.remaining,fun j => (hg j).sub,
      fun j hj => ((hg j).rest (mem_filter.mp hj).2).1,
      f.last.fit,?_,?_,grant_lengths hg⟩
    · intro i v
      rw [← Nat.cast_sum]
      exact (Nat.cast_le.mpr (grant_incidence hg ix (coloring p) i v)).trans (hB i v)
    · intro i v
      exact (Nat.cast_le.mpr (grant_windows hg ix (coloring p) i v)).trans (hT i v)

end Prime

theorem eventually_output (h : Prime.Splits.{u}) {θ : ℝ} (ht : 0 < θ) (hu : θ ≤ 1) :
    ∃ (W : ℝ) (D : ℕ), ∀ {V : Type u} [Fintype V] (b : Setup V),
      b.θ = θ → W ≤ b.w → D ≤ b.d → MainSplit b →
      StageOutput b.G b.A b.q b.d b.θ b.L₀ b.M₀ b.X₀ b.ks b.n := by
  obtain ⟨D,ε,K,hε,_,g⟩ := h
  obtain ⟨W,d,hh⟩ := Prime.eventually_ready.{u} D K hε ht
  refine ⟨W,d,?_⟩
  intro V _ b he hw hd main
  have hr := hh b he hw hd
  obtain ⟨f⟩ := run main
    (reassemble b (he.le.trans hu) hr.first hr.growth hr.adequate) (Prime.guard_size b)
  obtain ⟨p⟩ := Prime.finish hr g f
  exact Prime.output hr p

end LinearArboricity.Payment
