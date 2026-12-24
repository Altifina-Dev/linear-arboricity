import LinearArboricity.Regular
import LinearArboricity.Lower

/-! The minimum in §1 and the exact reduction in §2.4. -/

open scoped Classical
open SimpleGraph

namespace LinearArboricity

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {q d : ℕ}

theorem IsLinearForest.of_at_most_two_edges (h : G.edgeFinset.card ≤ 2) :
    IsLinearForest G := by
  refine ⟨?_, fun v => (G.degree_le_card_edgeFinset v).trans h⟩
  intro v p hp
  have h₁ := hp.three_le_length
  have h₂ := hp.isTrail.length_le_card_edgeFinset
  omega

/-- Assign one color to each edge, including the case of zero edges. -/
theorem singleton_partition (G : SimpleGraph V) :
    HasPartition G (Fintype.card G.edgeSet) := by
  let e := (Fintype.equivFin G.edgeSet).symm
  let F := fun i => fromEdgeSet ({(e i).val} : Set (Sym2 V))
  have sub (i) : (F i).edgeSet ⊆ {(e i).val} := by
    unfold F
    rw [edgeSet_fromEdgeSet]
    exact Set.diff_subset
  have le (i) : F i ≤ G := by
    intro x y h
    have hh : s(x,y) = (e i).val := sub i h
    exact (show s(x,y) ∈ G.edgeSet from hh.symm ▸ (e i).property)
  refine ⟨F, fun i => IsLinearForest.of_at_most_two_edges ?_, le, fun x y => ⟨?_, ?_⟩⟩
  · suffices ∀ H : SimpleGraph V, H.edgeSet ⊆ {(e i).val} → H.edgeFinset.card ≤ 2 from
      this (F i) (sub i)
    intro H hH
    have hs : H.edgeFinset ⊆ {(e i).val} := by
      intro a ha
      exact Finset.mem_singleton.mpr (hH (mem_edgeFinset.mp ha))
    exact (Finset.card_le_card hs).trans (by simp)
  · intro h
    let a : G.edgeSet := ⟨s(x,y), h⟩
    refine ⟨e.symm a, ?_, ?_⟩
    · exact (fromEdgeSet_adj _).mpr ⟨by simp [a], h.ne⟩
    · intro j hj
      apply e.injective
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext (show s(x,y) = (e j).val from sub j hj).symm
  · rintro ⟨i, hi, _⟩
    exact le i hi

theorem exists_partition (G : SimpleGraph V) : ∃ q, HasPartition G q :=
  ⟨_, singleton_partition G⟩

/-- Linear arboricity, the least possible number of classes. -/
noncomputable def la (G : SimpleGraph V) : ℕ := Nat.find (exists_partition G)

theorem la_spec (G : SimpleGraph V) : HasPartition G (la G) :=
  Nat.find_spec (exists_partition G)

theorem HasPartition.la_le (hp : HasPartition G q) : la G ≤ q :=
  Nat.find_min' (exists_partition G) hp

theorem la_lower (G : SimpleGraph V) : (G.maxDegree + 1) / 2 ≤ la G :=
  (la_spec G).lower

theorem la_regular_lower [Nonempty V] (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    d / 2 + 1 ≤ la G :=
  (la_spec G).regular_lower hreg hd

/-- The remaining odd-degree assertion, with a threshold uniform in the vertex type. -/
def OddUpper (D : ℕ) : Prop :=
  ∀ (k : ℕ), D ≤ 2 * k + 1 →
    ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V),
      G.IsRegularOfDegree (2 * k + 1) → HasPartition G (k + 1)

/-- The assertion of Theorem 1.2 of v44. -/
def RegularEquality : Prop :=
  ∃ D : ℕ, ∀ d ≥ D, ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V),
    G.IsRegularOfDegree d → la G = d / 2 + 1

/-- The large maximum degree case of the conjecture. -/
def LargeMaximumDegree : Prop :=
  ∃ D : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), D ≤ G.maxDegree →
    la G ≤ G.maxDegree / 2 + 1

theorem OddUpper.bounded {D : ℕ} (h : OddUpper.{u} D) (hD : D ≤ d)
    [Nonempty V] (hd : ∀ v, G.degree v ≤ d) : HasPartition G (d / 2 + 1) := by
  obtain ⟨W, fW, nW, H, hr, ⟨e⟩⟩ := odd_completion hd
  exact (h (d / 2) (by omega) H hr).pullback e

theorem OddUpper.regularEquality {D : ℕ} (h : OddUpper.{u} D) : RegularEquality.{u} := by
  refine ⟨D + 1, fun d hd V fV nV G hG => le_antisymm ?_ (la_regular_lower hG (by omega))⟩
  exact (h.bounded (d := d) (G := G) (by omega) (fun v => (hG v).le)).la_le

theorem OddUpper.largeMaximumDegree {D : ℕ} (h : OddUpper.{u} D) :
    LargeMaximumDegree.{u} := by
  refine ⟨D + 1, ?_⟩
  intro V fV G hG
  haveI : Nonempty V := by
    by_contra hV
    haveI : IsEmpty V := not_nonempty_iff.mp hV
    have hzero := G.maxDegree_le_of_forall_degree_le 0 (fun v => isEmptyElim v)
    omega
  exact (h.bounded (d := G.maxDegree) (G := G) (by omega) G.degree_le_maxDegree).la_le

end LinearArboricity
