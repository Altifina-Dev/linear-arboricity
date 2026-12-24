import LinearArboricity.FullBodyOrientationHistory
import LinearArboricity.FullAmbientBase

/-! Coarse groups with prescribed deletions. Distances and orientations
are measured in the original regular graph G₀. All occupied positions
and the final receiver belong to the smaller graph G. -/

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

noncomputable local instance (priority := 2500) ambientAdjDec (D : SimpleGraph V) : DecidableRel D.Adj :=
  fun _ _ => Classical.propDecidable _

structure Ambient (G₀ G L N H : SimpleGraph V) (A : Finset (Finset V))
    (P : Finset (SimpleGraph V)) (U X : Finset V) (q d : ℕ) (ks : List ℕ)
    (s : ℕ) (a : V → V → ℕ) (r : V → ℕ) (o : V → V → Bool)
    (L' N' : SimpleGraph V) (X' : Finset V) (R : Finset (Sym2 V))
    (F : Fin ks.length → Finset (Sym2 V)) : Prop where
  history : History G₀ H U d (target d) a o (tagCat P (flags r)) (test A P)
    (Protect.ceiling A P d) L N X 0 q ks s (edgeList (G \ (L ⊔ N))) (kernelSet H U)
      L' N' X' R F
  receiver : Transfer.Receiver G L' N' X'
  preserved : Cycles.Preserved L N (L' ⊔ N') X X' A
  tagged : ∀ D ∈ P, Waiting.Tagged D d s ks (fun i x => (portion D (F i)).degree x)
    (fun x => (portion D R).degree x)
  neighbors : ∀ D ∈ P, ∀ x, (degIn D (X' \ X) x : ℝ) ≤
    8 / log d ^ 2 * Protect.limit d D x
  unique : ∀ e : Sym2 V, tick (e ∈ G.edgeSet) =
    tick (e ∈ (L' ⊔ N').edgeSet) + tick (e ∈ R) + ∑ i, tick (e ∈ F i)
  ranks : Ranks G₀ H d a
  orientations : OrientedGroups G₀ H d s ks R F
  groups : Payment.Groups H U X' d s R F

theorem Ambient.ready {o : V → V → Bool} {L' M' : SimpleGraph V} {X' : Finset V}
    {R : Finset (Sym2 V)} {J : Fin ks.length → Finset (Sym2 V)}
    (h : Ambient G₀ G L N H A P U X q d ks s a r o L' M' X' R J)
    (sub : G ≤ G₀) (hb : Body.Prepared G L N H P d ρ θ) :
    ReadyGroups G L N H A P U X q d ks s a r o L' M' X' R J := by
  have hh : H ≤ G \ (L ⊔ N) := by rw [hb.bundle.cover]; exact le_sup_left
  exact ⟨h.history.smaller sub (fun _ _ he => (hh he).1) h.receiver.sub,
    h.receiver,h.preserved,h.tagged,h.neighbors,h.unique⟩

theorem Ambient.guards {o : V → V → Bool} {L' M' : SimpleGraph V} {X' : Finset V}
    {R : Finset (Sym2 V)} {J : Fin ks.length → Finset (Sym2 V)}
    (h : History G₀ H U d (target d) a o (tagCat P (flags r)) (test A P)
      (Protect.ceiling A P d) L N X 0 q ks s (edgeList (G \ (L ⊔ N))) (kernelSet H U)
        L' M' X' R J)
    (hb : Body.Prepared G L N H P d ρ θ)
    (hd : Pool.Large d) (hr : Transfer.Large K d) (hsub : G ≤ G₀)
    (hg : G₀.IsRegularOfDegree d) (hi : Cover.Initial G₀ A d L N X)
    (he : d = 2*q+1) (hs : Stage.Schedule (Stage.minimum d) q ks s) :
    Payment.Groups H U X' d s R J := by
  have hh : H ≤ G \ (L ⊔ N) := by
    rw [hb.bundle.cover]
    exact le_sup_left
  have hw : H ≤ G₀ := fun _ _ he => hsub (hh he).1
  have hg' := Payment.Coarse.guards h hb.bundle hw hd hr (Subset.refl _) (by
    symm
    refine inter_eq_right.mpr ?_
    intro e ha
    exact mem_list.mpr (edgeSet_mono hh (mem_edgeFinset.mp (mem_filter.mp ha).1))) (by
    intro x
    exact (Waiting.initial_neighbors hd hg hi ((portion_sub _ _).trans hw)
      (Waiting.root_cost hd he) x).trans (le_add_of_nonneg_right (by norm_num))) (by
    rw [Nat.cast_zero,zero_add]
    refine hs.length.trans (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (by norm_num))
    · have hp := hr.cover.degree
      exact_mod_cast (show 0 < q by omega)
    · exact_mod_cast (show q ≤ d by omega))
  refine ⟨?_⟩
  rintro (_|j)
  · exact hg'.1
  · exact hg'.2 j

theorem ambient_groups (hg : Sampling.Large θ d) (hd : Transfer.Large 4 d)
    (he : d = 2*q+1) (ha : ExteriorFamily A d) (hi : Cover.Initial G A d L N X)
    (hb : Body.Prepared G L N H P d ρ θ) (sched : Stage.Schedule (Stage.minimum d) q ks s)
    (h : Opening G L N H X U q d a r)
    (hw : LargeWalk d) (hp : Pool.Large d) (sub : G ≤ G₀)
    (hr : G₀.IsRegularOfDegree d) (h0 : Cover.Initial G₀ A d L N X)
    (room : ∀ v, (G \ (L ⊔ N)).degree v + (row σ S v).card ≤ 2*q)
    (bounds : Small σ S (δ * q + 8)) :
    ∃ a' o L' N' X' R F u₀ S' W, Ambient G₀ G L N H A P U X q d ks s a' r o L' N' X' R F ∧
      Series S S' W ∧ Ready σ u₀ o δ s R S' ∧
        ∀ i, Ready σ u₀ o δ (ks.get i) (F i) (W i) := by
  obtain ⟨hm,hu,_⟩ := target_size d
  have hh : H ≤ G \ (L ⊔ N) := by rw [hb.bundle.cover]; exact le_sup_left
  obtain ⟨o,ho⟩ := Sockets.first_branch sub hr h0 hh h hd hp he (Nat.cast_pos.mpr hm.pos) hu
  obtain ⟨a',hranks⟩ := Classical.axiomOfChoice (fun x =>
    sparse_orientation H (Body.ball G₀ x (Body.radius d)) (Body.cutoff d) (fun _ =>
      hb.bundle.sparse.on_ball (fun v => (hr v).le) hb.threshold.growth hb.threshold.ready x))
  have hr' : Ranks G₀ H d a' :=
    ⟨fun v => (hr v).le,fun _ _ he => sub (hh he).1,fun x => (hranks x).1,fun x => (hranks x).2⟩
  have ho' : Branch G₀ H N U X d q 0 (target d) a' o
      (edgeList (G \ (L ⊔ N))) (kernelSet H U) := by
    refine ⟨ho.set,ho.kernel,ho.directed,ho.quota,ho.outside,ho.allowed,ho.degree,?_,ho.neighbors⟩
    intro j
    letI : DecidableEq (Sym2 V) := rankDec
    exact (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans
      ((hr'.size j).trans (start_out hp he))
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
    coarse hr' hd hw hp (Nat.cast_pos.mpr hm.pos) sched hc (tagCat P (flags r))
      ho' (Transfer.receiver_initial h0) (by rw [Nat.cast_zero]; linarith only [sched.length,hl,hd.log]) hj
      (show Ready σ u₀ o δ q _ S from ⟨hq,bounds⟩)
  have account : ∀ e : Sym2 V, tick (e ∈ G.edgeSet) =
      tick (e ∈ (L' ⊔ N').edgeSet) + tick (e ∈ R) + ∑ i, tick (e ∈ F i) := by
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
  have hsub : L' ⊔ N' ≤ G := by
    intro x y he'
    by_contra ht
    have hc' := account s(x,y)
    rw [mem_edgeSet,mem_edgeSet] at hc'
    unfold tick at hc'
    rw [if_neg ht,if_pos he'] at hc'
    omega
  have rcv := hist.final.1
  refine ⟨a',o,L',N',X',R,F,u₀,S',W,?_,ser,rst,groups⟩
  exact ⟨hist,⟨hsub,rcv.linear,rcv.spanning,rcv.separate,rcv.matching,rcv.clear⟩,
    hist.preserves hd he sched h0,
    fun D hD => hist.tagged hb.bundle he hk hD,
    fun D hD => hist.neighborhood hd he sched hD,account,hr',
    hist.orientations hb.bundle h.order hr' sched hd hp he,
    Ambient.guards hist hb hp hd sub hr h0 he sched⟩

end LinearArboricity.Sockets
