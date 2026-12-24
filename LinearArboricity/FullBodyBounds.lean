import LinearArboricity.FullBodyCover

/-! The quantitative conclusions of §§8.2 and 8.4 with deleted
edges. The choice of pools may depend on the blocked set. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Body
open Scale

universe u

variable {V : Type u} [Fintype V] {G B N H R : SimpleGraph V} {d q : ℕ}
    {A : Finset (Finset V)} {X : Finset V} {θ ρ : ℝ} {P : Finset (SimpleGraph V)}

structure Bounds (G H : SimpleGraph V) (P : Finset (SimpleGraph V)) (d : ℕ)
    (ρ θ : ℝ) : Prop where
  size : ∀ J ∈ P, (verts J).card ≤ n0 d ∧ d/L2 d^12 ≤ (verts J).card
  point : ∀ J ∈ P, ∀ v ∈ verts J, 1/L2 d^12 ≤ share d J v
  volume : ∀ J ∈ P, (verts J).card/L2 d^12 ≤ weight d J ∧ d/L2 d^24 ≤ weight d J
  parts : ∀ J ∈ P, ∃ U W, Disjoint U W ∧ U ∪ W = verts J ∧ Sides J U ∧
    ∑ v ∈ U, share d J v = weight d J / 2 ∧ ∑ v ∈ W, share d J v = weight d J / 2
  total_mass : ∀ v, mass d P v ≤ 1
  overlap : ∀ v, ((P.filter fun J => v ∈ verts J).card : ℝ) ≤ L2 d^12
  ratio : ∀ J ∈ P, ∀ U W : Finset V, Disjoint U W → U ∪ W = verts J →
    min (∑ v ∈ U, share d J v) (∑ v ∈ W, share d J v) / L2 d^2100 ≤
      (cutSize J U : ℝ) / ((d:ℝ)-1)
  sparse : LocalSparse H d
  ambient : ∀ x U, U ⊆ ball G x (radius d) → U.Nonempty → ∃ v ∈ U, (degIn H U v:ℝ) < cutoff d
  positive : 0 < eta ρ θ
  escape : ∀ S ⊆ P, Small d θ S →
    eta ρ θ * total d S ≤ ∑ v, mass d S v * (1-mass d S v)

lemma below {J : SimpleGraph V} (h : Bounded G d) (hs : J ≤ G) : Bounded J d :=
  fun v => lt_of_le_of_lt (degree_le_of_le hs) (h v)

theorem Prepared.bounds (p : Prepared (G \ R) B N H P d ρ θ)
    (hg : G.IsRegularOfDegree d) : Bounds G H P d ρ θ := by
  have f := p.bundle.family
  have e := f.expander
  have h := p.threshold.ready
  refine ⟨fun J hj => ⟨(e J hj).size,(e J hj).order⟩,
    fun J hj _ hv => (e J hj).share_le h hv,
    fun J hj => ⟨(e J hj).weight_le h,(e J hj).lower h⟩,
    fun J hj => (e J hj).parts,fun v => (f.mass_bound h p.bounded v).2,
    f.overlap h p.bounded,?_,p.bundle.sparse,
    fun x _ hu => p.local_sparse_ambient hg x hu,p.eta_pos,p.escape⟩
  intro J hj U W hu hw
  exact (e J hj).ratio h (below p.bounded (f.sub J hj)) hu hw

theorem Prepared.pools {ks : List ℕ} {r : ℕ} (p : Prepared (G \ R) B N H P d ρ θ)
    (h : Pool.Large d) (hs : Stage.Schedule (Stage.minimum d) q ks r)
    (he : d = 2*q+1) (hne : ks ≠ []) (W : Finset V) :
    ∃ (last : Fin ks.length) (Q : Fin ks.length → SimpleGraph V → SimpleGraph V),
      last.val + 1 = ks.length ∧ Pool.Pools P d W (Pool.time (Scale.tau d) r ks) last Q :=
  Pool.exists_pools h hs he hne p.bundle.family p.bounded W

end LinearArboricity.Body
