import LinearArboricity.WaitingTrialCollapse

/-! A closed component of the incidence graph has balanced
coefficients at each hub. Summing these equations gives exactly
the required equality of the two kinds of tag edges. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Signs Splitting Links

variable {V U I : Type*} [Fintype V] [Fintype I] [Fintype U]
    {G : SimpleGraph V} {T K : Finset V} {p : V → V → Bool}
    {Q : Finset (Option U)} {a : V × Bool} {D : Input V I U}
    {z y : Point V U}

noncomputable def ports (V U : Type*) [Fintype V] : Finset (Point V U) :=
  univ.image Sum.inl

namespace Input

variable {e : Edge G I Q}

lemma misses (hz : ¬ D.linked G K p Q z (.inr none))
    (he : e ∈ piece (D.ends G K p Q) univ z) (b : Bool) :
    D.ends G K p Q e b ≠ .inr none := by
  intro hn
  apply hz
  rw [← hn]
  exact (mem_filter.mp he).2.trans (joined_edge (mem_univ _) false b)

omit [Fintype I] [Fintype U] in
lemma positions_real (D : Input V I U) (K : Finset V) (p : V → V → Bool)
    (Q : Finset (Option U)) (e : RealEdge G) :
    positions (D.ends G K p Q) (ports V U) (.inl e) = 2 := by
  rw [positions,ports,sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
  simp [inc,ends,sum_add_distrib]

omit [Fintype I] [Fintype U] in
lemma positions_tag (D : Input V I U) (G : SimpleGraph V) (K : Finset V) (p : V → V → Bool)
    (Q : Finset (Option U)) (i : I) :
    positions (D.ends G K p Q) (ports V U) (.inr (.inl i)) = 1 := by
  rw [positions,ports,sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
  simp [inc,ends,loose]

lemma coeffs_zero (hd : D.Equal Q) (G : SimpleGraph V) (K : Finset V) (p : V → V → Bool)
    (z : Point V U) (u : U) :
    ∑ e ∈ piece (D.ends G K p Q) univ z,
      contribution (D.ends G K p Q) (D.signs G Q) (.inr (some u)) e true = 0 := by
  let g := D.ends G K p Q
  by_cases hu : joined g univ z (.inr (some u))
  · rw [hu.piece_eq]
    refine Eq.trans (sum_subset (show piece g univ (.inr (some u)) ⊆ univ from filter_subset _ _)
      (fun e he hn => by dsimp [g] at hn; simp [contribution,off_piece he hn])) ?_
    have hh := D.hub_sum G K p Q u (fun _ => true)
    exact hh.trans (by simpa [value] using hd u)
  · refine sum_eq_zero fun e he => ?_
    have hh (b) : D.ends G K p Q e b ≠ .inr (some u) := by
      intro hn
      apply hu
      rw [← hn]
      exact (mem_filter.mp he).2.trans (joined_edge (mem_univ _) false b)
    simp [contribution,hh]

lemma coeffs_one (hz : ¬ D.linked G K p Q z (.inr none))
    (he : e ∈ piece (D.ends G K p Q) univ z) :
    ∑ u, contribution (D.ends G K p Q) (D.signs G Q) (.inr (some u)) e true =
      (if positions (D.ends G K p Q) (ports V U) e = 1 ∧ factor (D.signs G Q) e = -1
        then 1 else 0) -
      (if positions (D.ends G K p Q) (ports V U) e = 1 ∧ factor (D.signs G Q) e = 1
        then 1 else 0) := by
  rcases e with e|i|a
  · simp [positions_real,contribution,ends]
  · have hh : D.node i ≠ none := fun h => misses hz he true (congrArg Sum.inr h)
    obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp hh
    cases hs : D.side i <;>
      norm_num [positions_tag,contribution,ends,loose,signs,outlet,coeff,hu,value,hs,factor] <;> simp
  · exact False.elim (misses hz he false rfl)

theorem closed (hd : D.Equal Q) (hz : ¬ D.linked G K p Q z (.inr none)) :
    Closed (D.ends G K p Q) (D.signs G Q) (piece (D.ends G K p Q) univ z) (ports V U) := by
  constructor
  · rintro (e|i|a) he
    · exact .inr ⟨positions_real _ _ _ _ _,rfl⟩
    · exact .inl (positions_tag _ _ _ _ _ _)
    · exact False.elim (misses hz he false rfl)
  · have hh := sum_congr (s₁ := piece (D.ends G K p Q) univ z) rfl
      (fun _ he => coeffs_one hz he)
    rw [sum_comm] at hh
    simp only [coeffs_zero hd,sum_const_zero,sum_sub_distrib,← sum_filter,
      sum_const,nsmul_eq_mul,mul_one] at hh
    unfold tagsAt
    omega

end Input
end LinearArboricity.Terminal.Project
