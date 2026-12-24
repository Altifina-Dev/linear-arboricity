import LinearArboricity.CutTestPortExits
import LinearArboricity.PaymentSplit

/-!
One window is fixed on each eligible old path. Paths carrying a
window at the same vertex must have different colors. Consequently
even arbitrarily long paths have small dependency sets for (T6).
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open LinearArboricity.Scale Body

variable {V Y I : Type*} [Fintype V] [Fintype I] [Fintype Y] {k d : ℕ}
    {M : SimpleGraph V} {R : I → Fin k → Y → Finset V}
    {L : Sym2 V → Prop} {W : Sym2 V → Finset (Sym2 Y)}

def eligibleWindow (M : SimpleGraph V) (R : I → Fin k → Y → Finset V)
    (L : Sym2 V → Prop) (c : Fin k) (e : Sym2 V) :=
  e ∈ M.edgeFinset ∧ L e ∧ ∀ x ∈ e, inside R c univ x

structure FixedWindows (M : SimpleGraph V) (R : I → Fin k → Y → Finset V)
    (L : Sym2 V → Prop) (W : Sym2 V → Finset (Sym2 Y)) (d : ℕ) : Prop where
  length : ∀ c e, eligibleWindow M R L c e → (W e).card = Payment.window d
  unique : ∀ c e a, eligibleWindow M R L c e → eligibleWindow M R L c a →
    ∀ v ∈ pathEnds (W e), v ∈ pathEnds (W a) → e = a

noncomputable def windowsAt (M : SimpleGraph V) (R : I → Fin k → Y → Finset V)
    (L : Sym2 V → Prop) (W : Sym2 V → Finset (Sym2 Y)) (v : Y) :=
  M.edgeFinset.filter fun e ↦ (∃ c, eligibleWindow M R L c e) ∧ v ∈ pathEnds (W e)

lemma window_le (h : Pool.Large d) : Payment.window d * 2 ≤ n0 d^3 := by
  have hn : 2 ≤ n0 d := by
    exact_mod_cast (show (2:ℝ) ≤ n0 d by linarith only [h.bounds.large])
  have he : Payment.window d ≤ n0 d := by
    apply Nat.ceil_le.mpr
    exact (pow_le_pow_right₀ h.regular.one (by decide : 500 ≤ 2000)).trans
      (h.log_n.trans (Real.log_le_self (Nat.cast_nonneg _)))
  exact (Nat.mul_le_mul he hn).trans ((sq _).ge.trans
    (pow_le_pow_right₀ (by omega) (by decide : 2 ≤ 3)))

omit [Fintype Y] in
lemma FixedWindows.at_most (a : FixedWindows M R L W d) (v : Y) :
    (windowsAt M R L W v).card ≤ k := by
  let A (c) := M.edgeFinset.filter fun e ↦ eligibleWindow M R L c e ∧ v ∈ pathEnds (W e)
  have he : windowsAt M R L W v ⊆ univ.biUnion A := by
    intro e he
    obtain ⟨he,⟨c,hc⟩,hv⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨c,mem_univ _,mem_filter.mpr ⟨he,hc,hv⟩⟩
  have hh (c) : (A c).card ≤ 1 := by
    apply card_le_one.mpr
    intro e he b hb
    obtain ⟨he,hv⟩ := (mem_filter.mp he).2
    obtain ⟨hb,hu⟩ := (mem_filter.mp hb).2
    exact a.unique c e b he hb v hv hu
  refine (card_le_card he).trans ((card_biUnion_le_card_mul _ A 1 (fun c _ ↦ hh c)).trans ?_)
  rw [card_univ,Fintype.card_fin,mul_one]

lemma FixedWindows.tests (a : FixedWindows M R L W d) (b : Sites M R) (h : Pool.Large d) :
    WindowTests M (windowsAt M R L W) d k := by
  refine ⟨fun _ ↦ filter_subset _ _,a.at_most,fun x ↦ ?_⟩
  let B := (M.incidenceFinset x).filter fun e ↦ ∃ c, eligibleWindow M R L c e
  have he : (univ.filter fun v ↦ x ∈ pathEnds (windowsAt M R L W v)) ⊆
      B.biUnion (fun e ↦ pathEnds (W e)) := by
    intro v hv
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp (mem_filter.mp hv).2
    obtain ⟨he,hc,hw⟩ := mem_filter.mp he
    refine mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨?_,hc⟩,hw⟩
    rw [incidenceFinset_eq_filter]
    exact mem_filter.mpr ⟨he,Sym2.mem_toFinset.mp hx⟩
  have hb : B.card ≤ 1 := by
    refine (card_le_card (filter_subset _ _)).trans ?_
    rw [card_incidenceFinset_eq_degree]
    exact b.mate x
  have hh (e) (he : e ∈ B) : (pathEnds (W e)).card ≤ n0 d^3 := by
    obtain ⟨c,hc⟩ := (mem_filter.mp he).2
    exact (pair_size (W e)).trans (by rw [a.length c e hc]; exact window_le h)
  rw [← Nat.cast_pow]
  exact Nat.cast_le.mpr ((card_le_card he).trans
    ((card_biUnion_le_card_mul _ _ _ hh).trans (by simpa using Nat.mul_le_mul_right (n0 d^3) hb)))

end LinearArboricity.Cycles.StageRanks
