import LinearArboricity.LoadCounts
import LinearArboricity.LoadLengths
import LinearArboricity.LoadRanges

/-! Derivation of Table 1 from stage counts, the remainder subgraph and
the lengths inherited from the pools, selected windows and long cycles. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles

open Kind

universe u

variable {V : Type u} [Fintype V] {n d q s : ℕ} {G H : SimpleGraph V} {Z : Finset V}
    {F : Fin q → SimpleGraph V} {r : Fin q} {C L : Fin n → SimpleGraph V}
    {k : Fin n → Kind} {θ τ Λ d' : ℝ} {cost : Fin s → ℕ} {phase : Fin n → Fin s}

theorem derive_table (hθ : 0 < θ) (hθ' : θ < 1 / 10) (hd : G.IsRegularOfDegree d)
    (a : Index F r C) (h : Coloring G F r) (sub : ∀ i, L i ≤ C i)
    (hr : ∀ i ∈ family k rest, L i ≤ H) (hr' : ∀ x, (H.degree x : ℝ) ≤ d')
    (p : Sizes d θ τ Λ d') (b : StageCounts L k d τ s cost phase)
    (l : Lengths L k Z d θ τ Λ d') : Table (clean L Z) k d θ τ Λ d' := by
  have hp := p.pos
  have hΛ := zero_lt_one.trans_le p.lambda
  have hlog := zero_lt_one.trans_le p.log_degree
  have hlog' := zero_lt_one.trans_le p.log_remainder
  have hd' := p.rem_pos
  have he : (0 : ℝ) < d := hd'.trans_le p.high
  have h1 := p.large_range hθ hθ'
  have h2 := p.small_range
  have h3 := p.stage_range
  have h4 := p.rest_range
  have hs : Pairwise fun i j => Disjoint (clean L Z i).edgeSet (clean L Z j).edgeSet :=
    fun i j hij => (a.separate h hij).mono (edgeSet_mono ((clean_le _ _ _).trans (sub i)))
      (edgeSet_mono ((clean_le _ _ _).trans (sub j)))
  refine ⟨hp, hΛ, he, hd', hlog, hlog',
    ⟨by positivity, h1.lower, h1.upper, l.first hθ hθ' hp, ?_⟩,
    ⟨by positivity, h2.lower, h2.upper, l.other (by decide) l.windows, ?_⟩,
    ⟨by positivity, h3.lower, h3.upper, l.other (by decide) l.cycle, ?_⟩,
    ⟨by positivity, h4.lower, h4.upper, l.other (by decide) l.remainder, ?_⟩,
    ?_, ratio_le le_rfl p.lambda hθ p.second (by decide),
    ratio_le (by norm_num) p.log_degree hθ p.first (by decide),
    ratio_le (by norm_num) p.log_remainder hθ p.last (by decide)⟩
  · intro x
    exact count_stages (phase := phase) Z _ (by positivity) b.total _ x (fun i => b.ports i x)
  · exact b.small_count (fun i x => (degree_le_of_le (sub i)).trans (a.two h i x)) Z
  · intro x
    refine le_trans (count_le (H := G) hs _ ?_ x) (by rw [hd x])
    intro i _
    obtain ⟨j, _, hc⟩ := a.sub i
    exact (clean_le _ _ i).trans ((sub i).trans (hc.trans (h.sub j)))
  · intro x
    exact (count_le hs _ (fun i hi => (clean_le _ _ i).trans (hr i hi)) x).trans (hr' x)
  · simpa only [pow_one] using ratio_le (b := 2) (by norm_num)
      p.log_degree hθ p.first (le_refl 1)

end LinearArboricity.Cycles
