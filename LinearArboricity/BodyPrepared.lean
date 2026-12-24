import LinearArboricity.BodyStart
import LinearArboricity.Construction

/-! Composition of §8.2 with the reduction to stage outputs. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity

universe u

namespace Body

variable {V : Type u} [Fintype V] {G B N H : SimpleGraph V} {d : ℕ}
    {A : Finset (Finset V)} {X : Finset V} {θ ρ : ℝ} {P : Finset (SimpleGraph V)}

/-- Data available to every later stage. The escape bound subsumes the
use of the regular graph's density hypothesis in this construction. -/
structure Prepared (G B N H : SimpleGraph V) (P : Finset (SimpleGraph V)) (d : ℕ)
    (ρ θ : ℝ) : Prop where
  threshold : Threshold ρ θ d
  bounded : Bounded (G \ (B ⊔ N)) d
  bundle : Bundle (G \ (B ⊔ N)) d P H
  eta_pos : 0 < eta ρ θ
  escape : ∀ S ⊆ P, Small d θ S →
    eta ρ θ * total d S ≤ ∑ v, mass d S v * (1 - mass d S v)

theorem prepare (hd : Threshold ρ θ d) (hp : 0 < ρ) (ht : 0 < θ) (ht' : θ ≤ 1)
    (hreg : G.IsRegularOfDegree d) (hi : Cover.Initial G A d B N X)
    (hs : ∀ Y : Finset V, (Y.card : ℝ) ≤ (1 + θ) * d → Cluster.Sparse G d (ρ / 2) Y) :
    ∃ P H, Prepared G B N H P d ρ θ := by
  obtain ⟨P, H, b⟩ := decompose (G \ (B ⊔ N)) hd.ready
  have hb := remainder_bounded hreg hi
  refine ⟨P, H, hd, hb, b, eta_pos hp ht, ?_⟩
  intro S hS small
  exact (b.family.restrict hS).escape hd.ready hb (fun _ _ h => h.1)
    small hp ht ht' hd.escape hs

theorem Prepared.local_sparse (p : Prepared G B N H P d ρ θ)
    (hreg : G.IsRegularOfDegree d) (x : V) {U : Finset V}
    (hu : U ⊆ ball G x (radius d)) (hn : U.Nonempty) :
    ∃ v ∈ U, (degIn H U v : ℝ) < cutoff d :=
  p.bundle.sparse.on_ball (fun v => (hreg v).le)
    p.threshold.growth p.threshold.ready x hu hn

end Body

namespace Cycles

/-- Construction remaining from §8.3 on, with the schedule already chosen. -/
def BuildFromBodies : Prop :=
  ∀ θ ρ : ℝ, 0 < θ → θ < 1 / 10 → 0 < ρ → ρ < 1 / 10 →
    ∃ D : ℕ, ∀ q d : ℕ, D ≤ d → d = 2 * q + 1 →
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) (A : Finset (Finset V)),
      G.IsRegularOfDegree d → ExteriorFamily A d →
      ∀ B N X, Cover.Initial G A d B N X → ∀ P H, Body.Prepared G B N H P d ρ θ →
      ∀ ks r, ks ≠ [] → Stage.Schedule (Stage.minimum d) q ks r →
        StageOutput G A q d θ B N X ks r

theorem stages_of_bodies (build : BuildFromBodies.{u}) : BuildStages.{u} := by
  intro θ ρ ht ht' hp hp'
  obtain ⟨A, hA⟩ := Body.eventually_threshold hp ht
  obtain ⟨C, hC⟩ := build θ ρ ht ht' hp hp'
  refine ⟨max A C, ?_⟩
  intro q d hd he V fV nV G U hg hs ha B N X hi
  obtain ⟨h1, h2⟩ := max_le_iff.mp hd
  obtain ⟨P, H, p⟩ := Body.prepare (hA d h1) hp ht (by linarith) hg hi hs
  exact hC q d h2 he G U hg ha B N X hi P H p

end Cycles
end LinearArboricity
