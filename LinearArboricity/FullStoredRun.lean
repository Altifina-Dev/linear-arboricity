import LinearArboricity.FullStoredRecord

/-! Composition through all main stages. The invariant records the
chosen data for every previous batch in the actual final coloring. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V]
variable {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {v u : V}
    {c : ColorsAt b i s A}
    {z : Moves c W} {R : Moves.Places c}
open Cycles Cycles.StageRanks Cut Cut.Draw Cut.Join

open Terminal.Sequence

open Channel Sockets

def Detailed (b : Setup V) (σ : Spec V) (Y : b.Time → Bag V) :=
  Divides b (fun j _ _ t => Refinement σ (Y j) t)

variable {σ : Spec V} {Y : b.Time → Bag V} {P : Rule b}

set_option maxHeartbeats 1300000 in
theorem run_stored (main : Detailed b σ Y) (pay : CanPay P)
    (ht : b.θ ≤ 1) (hi : iota b.w ≤ b.θ/1000)
    (g : Scale.Growth 60000000 b.d) (hh : Frame.FilterReady.{u} b.d) :
    ∃ f : Run b (ListReport b) (Prime.guards b),
      ∀ i, BatchRecord P σ (Y i) i (f.last.F i) f.A := by
  have build (n : ℕ) (hn : n ≤ b.ks.length) :
      ∃ (a : Position b n) (A : Finset (Finset V)),
        Archive (ListReport b) (Prime.guards b) a A ∧ FinalBound a ∧
        ∀ j ∈ prior b.ks n, BatchRecord P σ (Y j) j (a.F j) A := by
    induction n with
    | zero =>
      refine ⟨Position.initial b,Prime.guards b,
        Archive.init (ListReport b) (Prime.guard_size b),?_,?_⟩
      · intro he
        have := b.last_index
        omega
      · simp [prior]
    | succ k ih =>
      let i : b.Time := ⟨k,hn⟩
      obtain ⟨s,A,h,_,previous⟩ := ih (by omega)
      have ha := h.watch (by omega)
      obtain ⟨c,hc⟩ := main i s A ha
      obtain ⟨z,hz⟩ := pay c ha
      obtain ⟨R,r,hs,hx⟩ := z.pick_exact ht hc.exit g hh
      refine ⟨r.joins.next,A ∪ r.fullWatch,h.advance r.joins (r.record_report ht hi g hs),
        r.joins.bound r.left,?_⟩
      intro j hj
      change j ∈ prior b.ks (i.val+1) at hj
      rw [prior_step] at hj
      change BatchRecord P σ (Y j) j (Function.update s.F i (filled c.F r.J) j) _
      rcases mem_insert.mp hj with hji|hj'
      · subst j
        rw [Function.update_self]
        exact ⟨s,A,c,z,R,r,hc,hz,z.bounds,hs,r.circuits g hs,hx,rfl,subset_union_right⟩
      · have hne : j ≠ i := by
          intro he; subst j
          exact (Nat.lt_irrefl _) (mem_filter.mp hj').2
        rw [Function.update_of_ne hne]
        exact (previous j hj').enlarge subset_union_left
  obtain ⟨s,A,h,hs,hj⟩ := build _ le_rfl
  exact ⟨⟨s,A,h,hs⟩,fun i => hj i (by simp [prior])⟩

end LinearArboricity.Payment
