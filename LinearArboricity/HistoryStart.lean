import LinearArboricity.CoarseProtect

/-! Initial data after the coarse splits and the choice of pools. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Splitting
open Potential Protect Scale

universe u

variable {V : Type u} [Fintype V] {G H L N : SimpleGraph V}
    {U X : Finset V} {q d s K : ℕ} {a : V → V → ℕ} {r : V → ℕ}
    {A : Finset (Finset V)} {P : Finset (SimpleGraph V)} {ks : List ℕ}
    {θ ρ : ℝ}

noncomputable def target (d : ℕ) : ℕ := 2 ^ Nat.log 2 ⌊L2 d ^ 2⌋₊

theorem target_size (d : ℕ) :
    Stage.Dyadic (target d) ∧ (target d : ℝ) ≤ L2 d ^ 2 ∧ L2 d ^ 2 < 2 * target d := by
  let t := ⌊L2 d ^ 2⌋₊
  have hh : 1 ≤ L2 d := Real.one_le_exp_iff.mpr (sq_nonneg _)
  have he : 1 ≤ t := Nat.le_floor <| by simpa using one_le_pow₀ (n := 2) hh
  have ha : target d ≤ t := Nat.pow_log_le_self _ (by omega)
  have hb : t < 2 * target d := by
    have hc := Nat.lt_pow_succ_log_self (by decide : 1 < 2) t
    rw [pow_succ'] at hc
    exact hc
  refine ⟨⟨_,rfl⟩,(Nat.cast_le.mpr ha).trans (Nat.floor_le (sq_nonneg _)),?_⟩
  have hg := Nat.lt_of_floor_lt hb
  push_cast at hg
  exact hg

noncomputable def flags (r : V → ℕ) (X : Finset V) (x y : V) := (decide (r x < r y),decide (y ∈ X))

structure ReadyGroups (G L N H : SimpleGraph V) (A : Finset (Finset V))
    (P : Finset (SimpleGraph V)) (U X : Finset V) (q d : ℕ) (ks : List ℕ)
    (s : ℕ) (a : V → V → ℕ) (r : V → ℕ) (o : V → V → Bool)
    (L' N' : SimpleGraph V) (X' : Finset V) (R : Finset (Sym2 V))
    (F : Fin ks.length → Finset (Sym2 V)) : Prop where
  history : History G H U d (target d) a o (tagCat P (flags r)) (test A P)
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

theorem ready_groups (hg : Sampling.Large θ d) (hd : Transfer.Large K d)
    (he : d = 2*q+1) (ha : ExteriorFamily A d) (hi : Cover.Initial G A d L N X)
    (hb : Body.Prepared G L N H P d ρ θ) (sched : Stage.Schedule (Stage.minimum d) q ks s)
    (h : Cycles.CoarseChoices G L N H X U q d 4 a ks s) (r : V → ℕ) :
    ∃ o L' N' X' R F, ReadyGroups G L N H A P U X q d ks s a r o L' N' X' R F := by
  obtain ⟨hm,hu,_⟩ := target_size d
  obtain ⟨o,hc⟩ := h _ _ (protect_all hg ha hb.bundle.family hb.bounded)
    (tagCat P (flags r)) _ (Nat.cast_pos.mpr hm.pos) hu
  obtain ⟨L',N',X',R,F,hh⟩ := hc.record
  refine ⟨o,L',N',X',R,F,hh,hh.final.1,hh.preserves hd he sched hi,
    fun D hD => hh.tagged hb.bundle he (by have := hg.degree; omega) hD,
    fun D hD => hh.neighborhood hd he sched hD,?_⟩
  have ht : ∀ e ∈ edgeList (G \ (L ⊔ N)), e ∉ (L ⊔ N).edgeSet := by
    rintro ⟨x,y⟩ he
    exact (show (G \ (L ⊔ N)).Adj x y from mem_list.mp he).2
  rintro ⟨x,y⟩
  rw [← hh.account ht,mem_list]
  change tick (G.Adj x y) = tick ((L ⊔ N).Adj x y) + tick (G.Adj x y ∧ ¬ (L ⊔ N).Adj x y)
  unfold tick
  by_cases hx : (L ⊔ N).Adj x y
  · rw [if_pos (hi.sub hx),if_pos hx,if_neg (fun h => h.2 hx)]
  · simp only [hx,not_false_eq_true,and_true,if_false,zero_add]

end LinearArboricity.Splitting
