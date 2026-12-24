import LinearArboricity.ChoiceJoin

/-!
# Combining the primary and spare choices

A packing of the primary edges leaves a set of missed labels. A sufficiently
small load of the missed labels on the spare edges completes the packing.
-/

open scoped Classical
open Finset SimpleGraph

namespace LinearArboricity.Cycles

universe u

variable {V : Type u} [Fintype V] {n b : ℕ} {α κ : ℝ} {M B : SimpleGraph V}
    {L A T : Fin n → SimpleGraph V} {U : Finset V} {S : Finset (Fin n)}

/-- The vertices of U are reserved together with their partners in M.
Lists A use only primary vertices and lists T use only reserved vertices. -/
structure ListReserve (M : SimpleGraph V) (L A T : Fin n → SimpleGraph V) (U : Finset V)
    (α κ : ℝ) : Prop where
  closed : ∀ x ∈ U, ∀ z, M.Adj x z → z ∈ U
  primary : ∀ j, A j ≤ L j
  spare : ∀ j, T j ≤ L j
  away : ∀ j x y, (A j).Adj x y → x ∉ U
  inside : ∀ j x y, (T j).Adj x y → x ∈ U
  retained : ∀ j, (1 - α / 3) * (L j).edgeFinset.card ≤ ((A j).edgeFinset.card : ℝ)
  saved : ∀ j, κ * (L j).edgeFinset.card ≤ ((T j).edgeFinset.card : ℝ)

/-- The graph B joins distinct ends with edges from the labels outside S. -/
structure Packing (M : SimpleGraph V) (A : Fin n → SimpleGraph V) (S : Finset (Fin n))
    (B : SimpleGraph V) : Prop where
  listed : ∀ e ∈ B.edgeSet, ∃ j ∉ S, e ∈ (A j).edgeSet
  unique : ∀ j ∉ S, ∃! e, e ∈ (A j).edgeSet ∧ e ∈ B.edgeSet
  linear : IsLinearForest (M ⊔ B)

private theorem list_index (l : Lists M L b α) {e : Sym2 V} {i j : Fin n}
    (hi : e ∈ (L i).edgeSet) (hj : e ∈ (L j).edgeSet) : i = j :=
  by_contra fun h ↦ Set.disjoint_left.mp (l.separate h) hi hj

theorem Packing.complete (p : Packing M A S B) (l : Lists M L b α)
    (r : ListReserve M L A T U α κ) (hp : ∀ j, 0 < (T j).edgeFinset.card)
    (hs : ∀ x, ∑ j ∈ S, ((T j).degree x : ℝ) / (T j).edgeFinset.card ≤ 1 / 64) :
    ∃ D, Pick L D ∧ IsLinearForest (M ⊔ D) := by
  obtain ⟨f, hf, hsep⟩ := choose_spares l.matching (fun j : ↥S ↦ T j) (fun j ↦ hp j)
    (fun x ↦ by have h := hs x; rw [← sum_attach S] at h; exact h)
  have hn (j) : ¬ (f j).IsDiag := (T j).not_isDiag_of_mem_edgeSet (hf j)
  have hl (j : ↥S) : f j ∈ (L j).edgeSet := edgeSet_mono (r.spare j) (hf j)
  have haway (j) : f j ∉ M.edgeSet := by
    obtain ⟨x, y, he⟩ : ∃ x y, f j = s(x, y) :=
      Sym2.inductionOn (f j) (fun x y ↦ ⟨x, y, rfl⟩)
    rw [he]
    exact (l.ends j x y (show s(x, y) ∈ (L j).edgeSet from he ▸ hl j)).2.2
  have hfree (j) (x : V) (hx : x ∈ f j) (z : V) (hz : x = z ∨ M.Adj x z)
      (w : V) (hzw : B.Adj z w) : False := by
    obtain ⟨y, he⟩ := Sym2.mem_iff_exists.mp hx
    have hu := r.inside j x y (show s(x, y) ∈ (T j).edgeSet from he ▸ hf j)
    obtain ⟨i, _, hi⟩ := p.listed s(z, w) hzw
    exact r.away i z w hi (hz.elim (fun h ↦ h ▸ hu) (r.closed x hu z))
  refine ⟨joins B f univ, ⟨?_, ?_⟩, joins_forest l.matching p.linear f hn haway hfree hsep _⟩
  · intro x y he
    rcases (mem_joins (B := B) (S := univ) (e := s(x, y)) hn).mp he with hb | ⟨j, _, hj⟩
    · obtain ⟨i, _, hi⟩ := p.listed _ hb
      exact ⟨i, edgeSet_mono (r.primary i) hi⟩
    · exact ⟨j, show s(x, y) ∈ (L j).edgeSet from hj ▸ hl j⟩
  intro i
  by_cases hi : i ∈ S
  · let j : ↥S := ⟨i, hi⟩
    refine ⟨f j, ⟨hl j, (mem_joins hn).mpr (.inr ⟨j, mem_univ _, rfl⟩)⟩, ?_⟩
    rintro e ⟨he, he'⟩
    rcases (mem_joins hn).mp he' with hb | ⟨k, _, rfl⟩
    · obtain ⟨k, hk, hk'⟩ := p.listed _ hb
      exact False.elim (hk (list_index l he (edgeSet_mono (r.primary k) hk') ▸ hi))
    · exact congrArg f (Subtype.ext (list_index l (hl k) he))
  · obtain ⟨a, ⟨ha, hb⟩, h⟩ := p.unique i hi
    refine ⟨a, ⟨edgeSet_mono (r.primary i) ha, (mem_joins hn).mpr (.inl hb)⟩, ?_⟩
    rintro e ⟨he, he'⟩
    rcases (mem_joins hn).mp he' with hb' | ⟨k, _, rfl⟩
    · obtain ⟨k, _, hk⟩ := p.listed _ hb'
      obtain rfl := list_index l he (edgeSet_mono (r.primary k) hk)
      exact h e ⟨hk, hb'⟩
    · exact False.elim (hi (list_index l (hl k) he ▸ k.property))

end LinearArboricity.Cycles
