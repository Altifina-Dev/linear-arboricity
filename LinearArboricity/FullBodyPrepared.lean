import LinearArboricity.BodyPrepared
import LinearArboricity.Pool

/-! The bipartite expanders and the sparse remainder after §8.1
deletions. The receiver is chosen in the original regular graph.
Deleted edges may meet the receiver because the decomposition
already excludes every receiver edge. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Body

universe u

variable {V : Type u} [Fintype V] {G B N H R : SimpleGraph V} {d : ℕ}
    {A : Finset (Finset V)} {X : Finset V} {θ ρ : ℝ} {P : Finset (SimpleGraph V)}

theorem prepare_deleted (hd : Threshold ρ θ d) (hp : 0 < ρ) (ht : 0 < θ) (ht' : θ ≤ 1)
    (hreg : G.IsRegularOfDegree d) (hi : Cover.Initial G A d B N X)
    (hs : ∀ Y : Finset V, (Y.card : ℝ) ≤ (1 + θ) * d → Cluster.Sparse G d (ρ / 2) Y)
    (R : SimpleGraph V) :
    ∃ P H, Prepared (G \ R) B N H P d ρ θ := by
  obtain ⟨P,H,b⟩ := decompose ((G \ R) \ (B ⊔ N)) hd.ready
  have hb : Bounded ((G \ R) \ (B ⊔ N)) d :=
    bounded_off hreg hi.sub
      (fun x => ((B ⊔ N).degree_pos_iff_mem_support _).mp (hi.spanning x))
      (fun _ _ h => ⟨h.1.1,h.2⟩)
  refine ⟨P,H,hd,hb,b,eta_pos hp ht,?_⟩
  intro S hS small
  exact (b.family.restrict hS).escape hd.ready hb (fun _ _ h => h.1.1)
    small hp ht ht' hd.escape hs

theorem Prepared.local_sparse_ambient (p : Prepared (G \ R) B N H P d ρ θ)
    (hreg : G.IsRegularOfDegree d) (x : V) {U : Finset V}
    (hu : U ⊆ ball G x (radius d)) (hn : U.Nonempty) :
    ∃ v ∈ U, (degIn H U v : ℝ) < cutoff d :=
  p.bundle.sparse.on_ball (fun v => (hreg v).le)
    p.threshold.growth p.threshold.ready x hu hn

end LinearArboricity.Body
