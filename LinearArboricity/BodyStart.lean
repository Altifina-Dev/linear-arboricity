import LinearArboricity.BodyRadius
import LinearArboricity.BodyEscape
import LinearArboricity.BodyRatio
import LinearArboricity.CoverVizing

/-! Initial receiver, bipartite expanders and sparse remainder of §§8.1–8.2.
Here there are no detachable edges, as in the main application. -/

open Finset SimpleGraph Real LinearArboricity.Scale
open scoped Classical

namespace LinearArboricity.Body
universe u

variable {V : Type u} [Fintype V] {G B N : SimpleGraph V} {d : ℕ}
    {A : Finset (Finset V)} {X : Finset V} {θ ρ : ℝ}

lemma bounded_off (hreg : G.IsRegularOfDegree d) {L R : SimpleGraph V}
    (hr : R ≤ G) (hs : ∀ x, x ∈ R.support) (hl : L ≤ G \ R) : Bounded L d := by
  intro x
  obtain ⟨y, hy⟩ := hs x
  have hsub : L.neighborFinset x ⊂ G.neighborFinset x := by
    constructor
    · exact fun _ h => (mem_neighborFinset _ _ _).mpr (hl ((mem_neighborFinset _ _ _).mp h)).1
    · exact fun h => (hl ((mem_neighborFinset _ _ _).mp
        (h ((mem_neighborFinset _ _ _).mpr (hr hy))))).2 hy
  exact lt_of_lt_of_eq (card_lt_card hsub) (hreg x)

lemma remainder_bounded (hreg : G.IsRegularOfDegree d)
    (r : Cover.Initial G A d B N X) : Bounded (G \ (B ⊔ N)) d :=
  bounded_off hreg r.sub
    (fun x => ((B ⊔ N).degree_pos_iff_mem_support _).mp (r.spanning x)) le_rfl

structure Threshold (ρ θ : ℝ) (d : ℕ) : Prop where
  cover : Cover.Large d
  tests : 20 * (log d)^8 ≤ (d : ℝ) ^ (0.04 : ℝ)
  ready : Ready d
  growth : Growth 33 d
  escape : 1 ≤ eps ρ θ * d

lemma eventually_threshold (hρ : 0 < ρ) (ht : 0 < θ) :
    ∃ D : ℕ, ∀ d ≥ D, Threshold ρ θ d := by
  obtain ⟨A, hA⟩ := Cover.eventually_ready
  obtain ⟨B, hB⟩ := eventually_growth 2
  obtain ⟨C, hC⟩ := eventually_growth 33
  obtain ⟨E, hE⟩ := eventually_escape hρ ht
  refine ⟨max (max A B) (max C E), fun d hd => ?_⟩
  have ha := hA d (by omega)
  exact ⟨ha.1, ha.2, ready (hB _ (by omega)), hC _ (by omega), hE _ (by omega)⟩

theorem start (h : Threshold ρ θ d) (hreg : G.IsRegularOfDegree d)
    (ha : ExteriorFamily A d) :
    ∃ B N X P H, Cover.Initial G A d B N X ∧
      (∀ S ∈ A, 9 / 10 * (S.card : ℝ) ≤ ((S.filter fun x => x ∈ N.support).card : ℝ)) ∧
      Bounded (G \ (B ⊔ N)) d ∧ Bundle (G \ (B ⊔ N)) d P H := by
  obtain ⟨B, N, X, r⟩ := Cover.initial h.cover hreg ha
  obtain ⟨P, H, b⟩ := decompose (G \ (B ⊔ N)) h.ready
  exact ⟨B, N, X, P, H, r, fun _ hs => r.coverage h.cover ha h.tests hs,
    remainder_bounded hreg r, b⟩

end LinearArboricity.Body
