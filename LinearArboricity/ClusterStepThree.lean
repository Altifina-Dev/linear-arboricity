import LinearArboricity.ClusterConflicts
import LinearArboricity.StarIteration
import LinearArboricity.ToReceiver

/-! Final accounting for Step 3 in §2.4. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cluster

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {d q : ℕ} {θ γ ρ : ℝ}
  {S R : Finset (Pair V)} {D : Pair V → Finset V} {s : Pair V → ℕ}
  {M : Pair V → V → Finset V} {P : Pair V} {F B : Fin q → SimpleGraph V} {r : Fin q}
  {T : Finset (Candidate V q)} {e f : Candidate V q}


theorem Moved.unaffected (hb : Moved G S F B r T)
    (ht : Chosen G S d D M R F r T) (a : AfterExchanges G S d θ γ D s M R F r)
    (hs : Selection G d θ (θ / 2) ρ S) (hp : P ∈ S)
    (hn : ∀ e ∈ T, e.part ≠ P) : FixedAt B F P.1 := by
  intro x hx
  refine hb.off x (fun e he => ?_)
  have h := ht.good e he
  exact ⟨fun eq => h.not_other a hs hp (hn e he) (eq ▸ hx),
    fun eq => mem_free.mp (h.center a) P hp (eq ▸ hx)⟩

/-- Distinct old colors in the same part yield distinct odd colors. -/
theorem Moved.odd_bound (hb : Moved G S F B r T)
    (ht : Chosen G S d D M R F r T) (P : Pair V) :
    GroupSize T P ≤ oddCount B P.1 := by
  rw [← card_oddColors]
  refine card_le_card_of_injOn Candidate.color ?_ ?_
  · intro e he
    obtain ⟨heT, heP⟩ := mem_filter.mp he
    subst P
    have h := (ht.good e heT).even
    rw [← hb.changed e heT, Nat.odd_add_one, not_not] at h
    exact mem_oddColors.mpr h
  · intro e he f hf hcol
    obtain ⟨heT, heP⟩ := mem_filter.mp he
    obtain ⟨hfT, hfP⟩ := mem_filter.mp hf
    by_contra hn
    exact ht.apart heT hfT hn (.inr ⟨heP.trans hfP.symm, .inl hcol⟩)

theorem step_three (c : AfterExchanges G S d θ γ D s M R F r)
    (h : Scales θ γ ρ d) (hs : Selection G d θ (θ / 2) ρ S)
    (hg : 2000000 * γ ≤ θ ^ 2) (hst : Stuck F (remaining G S d D M R F r))
    (hb : ∀ P ∈ R, ∀ i, (cutSize (F i) P.1 : ℝ) + need G S d P ≤ γ * d) :
    ∃ B, Partitions (exterior G S) B ∧
      (∀ P ∈ R, CrossProgress G (exterior G S) B P.1 d (γ * d)) ∧
      ∀ P ∈ S, P ∉ R → FixedAt B F P.1 := by
  have hg' : 120000 * γ ^ 2 ≤ θ ^ 2 := by
    linarith only [hg, h.positive, mul_le_mul_of_nonneg_right h.small h.positive.le]
  obtain ⟨T, ht, hq⟩ := representatives c h hg (remaining G S d D M R F r)
    (fun _ he => mem_remaining.mp he) (fun _ hp hd => c.count h hg' hp hd)
    (fun _ he => c.conflict h hs hst he)
  obtain ⟨B, hm⟩ := ht.move c hs
  refine ⟨B, hm.partition, ?_, ?_⟩
  · intro P hP
    have hp := (c.active P hP).1
    constructor
    · intro i
      have hw : GroupSize T P ≤ need G S d P + 1 := by
        rw [hq]
        unfold Quota
        split <;> omega
      have hu := (hm.increase P hp i).trans (Nat.add_le_add_left hw _)
      have hr : (cutSize (B i) P.1 : ℝ) ≤
          (cutSize (F i) P.1 : ℝ) + ((need G S d P : ℝ) + 1) := by exact_mod_cast hu
      linarith only [hr, hb P hP i]
    · change need G S d P ≤ oddCount B P.1
      by_cases hl : oddCount F P.1 < need G S d P
      · have ho := hm.odd_bound ht P
        rw [hq, Quota, if_pos ⟨hP, hl⟩] at ho
        exact (Nat.le_succ _).trans ho
      · have he := hm.unaffected ht c hs hp (fun e he eq => hl (eq ▸ (ht.good e he).deficient))
        simpa only [oddCount, he.cut_eq] using (le_of_not_gt hl)
  · intro P hp hP
    exact hm.unaffected ht c hs hp fun e he eq => hP (eq ▸ (ht.good e he).active)

end LinearArboricity.Cluster
