import LinearArboricity.FullBuildScales
import LinearArboricity.FullHostBuild
import LinearArboricity.FullBodyPrepared

/-! Taking a single degree threshold for the initial cover, deconstruction,
coarse groups, marked stages, and the final cycle lists. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Sockets

open Payment

universe u


structure Uniform (θ ρ w δ : ℝ) (d : ℕ) : Prop where
  bound : StageBound.{u} θ ρ w δ d
  cover : Cover.Large d
  scale : Scale.Ready d θ
  sample : Sampling.Large θ d
  body : Body.Threshold ρ θ d
  pool : Pool.Large d
  first : Transfer.Large 4 d
  second : Transfer.Large 8 d
  last : Transfer.Large Endgame.power d
  walk : Splitting.LargeWalk d

theorem uniform (main : CompleteMain.{u}) (prime : Prime.Marked.Splits.{u})
    {θ ρ : ℝ} (ht : 0 < θ) (ht' : θ < 1 / 10) (hp : 0 < ρ) (hp' : ρ < 1 / 10) :
    ∃ (w δ : ℝ), 0 < δ ∧ ∃ D : ℕ, ∀ d ≥ D, Uniform.{u} θ ρ w δ d := by
  obtain ⟨w,δ,hδ,A,hA⟩ := stage_bound main prime ht ht' hp hp'
  obtain ⟨B,hB⟩ := Cover.eventually_ready
  obtain ⟨C,hC⟩ := Scale.ready_eventually ht
  obtain ⟨D,hD⟩ := Sampling.large_eventually ht
  obtain ⟨E,hE⟩ := Body.eventually_threshold hp ht
  obtain ⟨F,hF⟩ := Pool.eventually_large
  obtain ⟨I,hI⟩ := Transfer.eventually_large 4
  obtain ⟨J,hJ⟩ := Transfer.eventually_large 8
  obtain ⟨K,hK⟩ := Transfer.eventually_large Endgame.power
  obtain ⟨M,hM⟩ := Scale.eventually_growth (40 * (20 * Transfer.r0 + 1000))
  refine ⟨w,δ,hδ,max (max (max A B) (max C D)) (max (max E F) (max (max I J) (max K M))),?_⟩
  intro d hd
  simp only [max_le_iff] at hd
  obtain ⟨⟨⟨a,b⟩,c,e⟩,⟨f,g⟩,⟨i,j⟩,k,m⟩ := hd
  exact ⟨hA d a,(hB d b).1,hC d c,hD d e,hE d f,hF d g,hI d i,hJ d j,hK d k,hM d m⟩

variable {θ ρ w δ : ℝ} {d q : ℕ}

theorem Uniform.power (h : Uniform.{u} θ ρ w δ d) :
    40 * log d ^ 8 ≤ (d : ℝ) ^ (0.04 : ℝ) := by
  have hl := h.scale.large
  have hl' := h.scale.growth.log_degree
  refine le_trans ?_ h.sample.tests
  refine le_trans ?_ (pow_le_pow_right₀ hl'.le (by decide : 9 ≤ 201))
  conv_rhs => rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (by linarith only [hl]) (by positivity)

theorem Uniform.cost (h : Uniform.{u} θ ρ w δ d) : 100000 ≤ Scale.L2 d :=
  (h.bound.constant.trans h.bound.scales.degree).trans ((le_self_pow₀ h.pool.sizes.log_degree.le
    (show 5000 ≠ 0 by decide)).trans h.pool.sizes.log_le)

variable {V : Type u} [Fintype V] {G E R : SimpleGraph V} {σ : Spec V}

theorem Uniform.small (h : Uniform.{u} θ ρ w δ d) (hδ : 0 < δ) (he : d = 2*q + 1)
    (hm : Cycles.Detach.Marked G E σ.site σ.cls d (δ / 3)) (hr : R ≤ E) :
    Small σ R.edgeFinset (δ*q + 8) := by
  have hd : 1 < d := by exact_mod_cast h.scale.growth.degree
  have hq : (d : ℝ) ≤ 3*q := by exact_mod_cast (show d ≤ 3*q by omega)
  have bound : δ / 3 * d ≤ δ*q + 8 := by
    linarith only [mul_le_mul_of_nonneg_left hq hδ.le]
  have sub : R.edgeFinset ⊆ E.edgeFinset := fun _ h ↦
    mem_edgeFinset.mpr (edgeSet_mono hr (mem_edgeFinset.mp h))
  refine ⟨fun v ↦ ?_,fun c ↦ ?_⟩
  · exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))).trans
      ((hm.local_bound v).trans bound)
  · exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))).trans
      ((hm.class_bound c).trans bound)

end LinearArboricity.Sockets
