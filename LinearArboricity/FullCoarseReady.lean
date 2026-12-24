import LinearArboricity.FullCoarseOpening
import LinearArboricity.FullCoarseHistory

/-! Initial coarse groups with their socket sets. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Sockets
open Splitting
open Potential Protect Scale

universe u

variable {V : Type u} [Fintype V] {G H L N : SimpleGraph V}
    {U X : Finset V} {q d s K : ℕ} {a : V → V → ℕ} {r : V → ℕ}
    {A : Finset (Finset V)} {P : Finset (SimpleGraph V)} {ks : List ℕ}
    {θ ρ : ℝ}

variable {G₀ : SimpleGraph V} {σ : Spec V} {S : Bag V} {δ : ℝ}

noncomputable local instance (priority := 2500) adjDec (D : SimpleGraph V) : DecidableRel D.Adj :=
  fun _ _ => Classical.propDecidable _

theorem ready_groups (hg : Sampling.Large θ d) (hd : Transfer.Large 4 d)
    (he : d = 2*q+1) (ha : ExteriorFamily A d) (hi : Cover.Initial G A d L N X)
    (hb : Body.Prepared G L N H P d ρ θ) (sched : Stage.Schedule (Stage.minimum d) q ks s)
    (h : Opening G L N H X U q d a r)
    (hw : LargeWalk d) (hp : Pool.Large d) (sub : G ≤ G₀)
    (hr : G₀.IsRegularOfDegree d) (h0 : Cover.Initial G₀ A d L N X)
    (room : ∀ v, (G \ (L ⊔ N)).degree v + (row σ S v).card ≤ 2*q)
    (bounds : Small σ S (δ * q + 8)) :
    ∃ o L' N' X' R F u₀ S' W, ReadyGroups G L N H A P U X q d ks s a r o L' N' X' R F ∧
      Series S S' W ∧ Ready σ u₀ o δ s R S' ∧
        ∀ i, Ready σ u₀ o δ (ks.get i) (F i) (W i) := by
  obtain ⟨hm,hu,_⟩ := target_size d
  have hh : H ≤ G \ (L ⊔ N) := by rw [hb.bundle.cover]; exact le_sup_left
  obtain ⟨o,ho⟩ := Sockets.first_branch sub hr h0 hh h hd hp he (Nat.cast_pos.mpr hm.pos) hu
  obtain ⟨u₀,hq⟩ := Payment.Prime.Marked.occupy (σ := σ) (S := S) ho.directed ho.quota room
  have hj : q ≤ d := by omega
  have hk : 0 < q := by
    have := (Stage.minimum_power d).pos
    have := sched.remainder.1
    have := sched.sum
    omega
  have hl := Real.log_le_log (Nat.cast_pos.mpr hk) (Nat.cast_le.mpr hj)
  have hc := protect_all hg ha hb.bundle.family hb.bounded
  obtain ⟨L',N',X',R,F,S',W,hist,ser,rst,groups⟩ :=
    coarse h.ranks hd hw hp (Nat.cast_pos.mpr hm.pos) sched hc (tagCat P (flags r))
      ho h.receiver (by rw [Nat.cast_zero]; linarith only [sched.length,hl,hd.log]) hj
      (show Ready σ u₀ o δ q _ S from ⟨hq,bounds⟩)
  refine ⟨o,L',N',X',R,F,u₀,S',W,?_,ser,rst,groups⟩
  refine ⟨hist,hist.final.1,hist.preserves hd he sched hi,
    fun D hD => hist.tagged hb.bundle he (by have := hg.degree; omega) hD,
    fun D hD => hist.neighborhood hd he sched hD,?_⟩
  have ht : ∀ e ∈ edgeList (G \ (L ⊔ N)), e ∉ (L ⊔ N).edgeSet := by
    rintro ⟨x,y⟩ he
    exact (show (G \ (L ⊔ N)).Adj x y from mem_list.mp he).2
  rintro ⟨x,y⟩
  rw [← hist.account ht,mem_list]
  change tick (G.Adj x y) = tick ((L ⊔ N).Adj x y) + tick (G.Adj x y ∧ ¬ (L ⊔ N).Adj x y)
  unfold tick
  by_cases hx : (L ⊔ N).Adj x y
  · rw [if_pos (hi.sub hx),if_pos hx,if_neg (fun h => h.2 hx)]
  · simp only [hx,not_false_eq_true,and_true,if_false,zero_add]

end LinearArboricity.Sockets
