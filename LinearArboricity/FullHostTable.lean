import LinearArboricity.FullMarkedOutput
import LinearArboricity.FullDetachInput

/-! The stage count in Table 1 only needs an upper bound on the degree
of the old graph. During finalization retain the exact cycle index. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles

open Kind

universe u

variable {V : Type u} [Fintype V] {n d q s : ℕ} {G H : SimpleGraph V} {Z : Finset V}
    {F : Fin q → SimpleGraph V} {r : Fin q} {C L : Fin n → SimpleGraph V}
    {k : Fin n → Kind} {θ τ Λ d' : ℝ} {cost : Fin s → ℕ} {phase : Fin n → Fin s}

theorem derive_table_le (hθ : 0 < θ) (hθ' : θ < 1 / 10) (hd : ∀ x, G.degree x ≤ d)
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
    refine le_trans (count_le (H := G) hs _ ?_ x) (Nat.cast_le.mpr (hd x))
    intro i _
    obtain ⟨j, _, hc⟩ := a.sub i
    exact (clean_le _ _ i).trans ((sub i).trans (hc.trans (h.sub j)))
  · intro x
    exact (count_le hs _ (fun i hi => (clean_le _ _ i).trans (hr i hi)) x).trans (hr' x)
  · simpa only [pow_one] using ratio_le (b := 2) (by norm_num)
      p.log_degree hθ p.first (le_refl 1)

end LinearArboricity.Cycles

namespace LinearArboricity.Cycles

universe u

variable {V : Type u} [Fintype V] {n d q : ℕ} {G B N : SimpleGraph V}
    {X Z : Finset V} {A : Finset (Finset V)} {θ τ Λ d' : ℝ}
    {F : Fin q → SimpleGraph V} {r : Fin q} {C L : Fin n → SimpleGraph V}
    {k : Fin n → Kind}

theorem finalize_indexed (hθ : 0 < θ) (hθ' : θ < 1 / 10) (hd : (1 : ℝ) ≤ d)
    (ht : 40 * (log d)^8 ≤ (d : ℝ) ^ (0.04 : ℝ)) (ha : ExteriorFamily A d)
    (h : Cover.Initial G A d B N X) (p : Preserved B N (F r) X Z A)
    (color : Coloring G F r) (a : Index F r C) (sub : ∀ i, L i ≤ C i)
    (rows : Table (clean L Z) k d θ τ Λ d') :
    ∃ T : Fin n → SimpleGraph V, (∀ i, T i ≤ C i) ∧ Host G A d θ (Function.Embedding.refl V) G F r
      (keep (F r) (· ∈ Z)) (freeEdges (F r) Z) T := by
  obtain ⟨T, trunc⟩ := truncate (clean L Z) d
  have hc (i) := (clean_le L Z i).trans (sub i)
  have he (i) := (trunc.subset i).trans (hc i)
  have b := rows.budget trunc hθ hθ'
    (fun i j hij => (a.separate color hij).mono (edgeSet_mono (hc i)) (edgeSet_mono (hc j)))
    (fun i x => (degree_le_of_le (hc i)).trans (a.two color i x))
  refine ⟨T, he, fun _ _ e => e, color.sub, color.unique, color.receiver, p.split h,
    free_separate _ _, p.matching h, fun _ hs => p.coverage h hd ha ht hs,
    color.degree, b, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨i, _, hs⟩ := a.sub j
    exact (he j).trans (hs.trans (color.sub i))
  · intro j x y e
    have hh := trunc.subset j e
    refine ⟨(p.free h).mpr hh.2.1, (p.free h).mpr hh.2.2, fun hm => ?_⟩
    obtain ⟨i, hi, hs⟩ := a.sub j
    exact hi ((color.unique x y (color.sub r hm.1)).unique (hs (he j e)) hm.1)
  · intro i hi x w hw
    obtain ⟨j, hj⟩ := a.covers i hi x w hw
    refine ⟨j, fun _ e => ?_⟩
    have hh := edgeSet_mono (he j) e
    rw [hj] at hh
    exact hh

end LinearArboricity.Cycles
