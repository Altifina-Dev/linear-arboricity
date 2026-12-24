import LinearArboricity.FullLedgerRun
import LinearArboricity.FullPrimeTwo

/-! The two orientation quotas cover both the remaining real edges and
the names of detached edges that are still uncolored. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment

open Body Scale Waiting Splitting Cycles Cycles.StageRanks Terminal.Sequence Sockets

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {σ : Spec V}
    {S T : Bag V} {W : b.Time → Bag V} {u₀ : Dir V}

open Potential Prime.Marked

lemma portion_with_sites {E : Finset (Sym2 V)} {o : V → V → Bool} {k : ℕ}
    (ho : DirectedSet E o) (hq : Seats σ T u₀ E o k) (H : SimpleGraph V) (x : V) :
    (portion H E).degree x + (row σ T x).card ≤ 2*k := by
  have hh (i : Bool) : (Balance.piece ((portion H E).neighborFinset x) (o x) i).card +
      (atRow σ T u₀ x i).card ≤ k := by
    refine le_trans (Nat.add_le_add_right ?_ _) (hq x i)
    refine card_le_card_of_injOn (fun y ↦ s(x,y)) ?_ ?_
    · intro y hy
      obtain ⟨hy,hi⟩ := mem_filter.mp hy
      have he := (mem_neighborFinset _ _ _).mp hy
      exact mem_occupied.mpr ⟨he.2,(ho.at_end he.2 hi).1⟩
    · intro y _ z _ he
      rcases Sym2.eq_iff.mp he with h|h
      · exact h.2
      · exact h.2.trans h.1
  have hf := hh false
  have ht := hh true
  unfold atRow at hf ht
  rw [← card_neighborFinset_eq_degree,← Balance.piece_count _ (o x),
    ← Balance.piece_count _ u₀]
  omega

lemma Setup.vacant_marked (h : Seats σ T u₀ b.R b.o b.n) (v : V) :
    b.remainder.degree v + (∑ j : b.BodyID, b.reserve j v) + (row σ T v).card ≤ 2*b.n := by
  have ho := (final_quota b.ready.history).1
  have hh := portion_with_sites ho h (b.G \ (b.L₀ ⊔ b.M₀)) v
  have he := (parts_apart b.prepared.bundle b.R).degree v
  rw [parts_join b.prepared.bundle,Fintype.sum_option] at he
  exact (Nat.add_le_add_right he.ge _).trans hh

lemma Position.fit_marked (s : Position b b.ks.length) (h : Seats σ T u₀ b.R b.o b.n)
    (v : V) : s.remaining.degree v + (row σ T v).card ≤ 2*b.n := by
  have he : s.remaining.degree v ≤ b.remainder.degree v + (joined s.D univ).degree v := by
    convert degree_sup b.remainder (joined s.D univ) v using 1
    unfold remaining
    congr 1
    exact Subsingleton.elim _ _
  refine (Nat.add_le_add_right (he.trans (Nat.add_le_add_left
    ((Payment.degree_sum s.D v).trans ?_) _)) _).trans (Setup.vacant_marked h v)
  exact sum_le_sum (fun j _ ↦ ((s.state j).done v).le)

namespace Prime

variable {D : ℕ} {ε K : ℝ} {P : Result b}

lemma finish_marked (h : Ready D ε K b) (g : Marked.Procedure.{u} D ε K)
    (f : Run b P (guards b)) (hs : Seats σ T u₀ b.R b.o b.n)
    (ht : Small σ T ((32*iota b.w)^4*size b+100)) :
    ∃ p : Pass f K, ∃ R, Sockets.Painted σ T p.F R := by
  obtain ⟨a,ha⟩ := local_ranks f h.narrow h.large
  have hi := b.scales.iota_pos
  exact Marked.paint g h.floor h.next
    ((lower_margin b).trans (by linarith only [hi]))
    (h.loss.trans (by linarith only [hi]))
    (h.loss.trans (by linarith only [b.scales.iota_bound]))
    h.large (small_size b) rfl (Stage.minimum_power _) b.schedule.remainder.1
    b.schedule.remainder.2 (in_host f.last) ha f.last.unused (f.last.fit_marked hs)
    (residue_blocked f) (old_watch f) ht

end Prime
end LinearArboricity.Payment
