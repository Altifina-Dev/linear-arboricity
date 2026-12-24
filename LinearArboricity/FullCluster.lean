import LinearArboricity.Clusters
import LinearArboricity.Reversal
import Mathlib.Data.Nat.Cast.Order.Field

/-! The exact bounds and prescribed clusters of v44 Lemmas 2.3–2.5. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity

universe u

variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {d a q : ℕ} {I : Finset V}
    {θ β ρ : ℝ} {A : Finset (Finset V)}

namespace Cluster

/-- Lemma 2.3 including all the prescribed sets. Bounds even allows
nonpositive θ, since no lower bound on θ is used in the proof. -/
theorem full_clusters (h : Bounds G d θ β ρ) (ha : Prescribed G d θ β ρ A) :
    ∃ S : Finset (Finset V × Finset V),
      (S : Set (Finset V × Finset V)).PairwiseDisjoint Prod.fst ∧
      (∀ P ∈ S, P.2 ⊆ P.1 ∧ (1 - 2*√ρ) * d ≤ (P.2.card : ℝ) ∧
        (P.1.card : ℝ) ≤ (1 + θ + 5*√ρ) * d ∧
        (∀ x ∈ P.1, (1 - β)*d ≤ (degIn G P.1 x : ℝ)) ∧
        (cutSize G P.1 : ℝ) ≤ 4*√ρ*d^2 ∧
        ∀ x ∈ P.2, ((G.neighborFinset x \ P.1).card : ℝ) ≤ 3*√ρ*d) ∧
      (∀ x ∈ free S, ∀ P ∈ S, (degIn G P.1 x : ℝ) < (1 - β) * d) ∧
      (∀ Y ⊆ free S, (Y.card : ℝ) ≤ (1 + θ) * d → Sparse G d ρ Y) ∧
      ∀ X ∈ A, (X,X) ∈ S := by
  obtain ⟨S,hs,hx⟩ := exists_clusters_with h ha
  refine ⟨S,hs.disjoint,fun P hp ↦ ?_,hs.outside,hs.sparse,hx⟩
  have p := hs.part P hp
  exact ⟨p.subset,p.lower,p.upper h.degree_pos,p.minimum,p.cut,p.external⟩

end Cluster

/-- Agreement stated with the actual outside-vertex neighbor counts. -/
def MatchesOutside (I : Finset V) (G H : SimpleGraph V) :=
  (∀ x ∉ I, ∀ y ∉ I, G.Adj x y ↔ H.Adj x y) ∧ ∀ x ∉ I, degIn G I x = degIn H I x

theorem AgreesOutside.matches (a : AgreesOutside I G H) : MatchesOutside I G H :=
  ⟨a.adj,fun _ hx ↦ a.degIn_eq hx⟩

/-- Lemma 2.4 in the original agreement convention. -/
theorem full_reversal {u v : V} (hne : u ≠ v) (hn : ¬G.Adj u v)
    (F : Fin q → SimpleGraph V) (hf : Partitions (compress G u v) F) :
    ∃ F', Partitions G F' ∧ ∀ i, MatchesOutside {u,v} (F' i) (F i) := by
  obtain ⟨F',hp,hm⟩ := reversal G u v hne hn F hf
  exact ⟨F',hp,fun i ↦ (hm i).matches⟩

noncomputable def incidentEdges (G : SimpleGraph V) (I : Finset V) :=
  G.edgeFinset.filter fun e ↦ ∃ x ∈ I, x ∈ e

lemma incidentEdges_card (hi : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    (incidentEdges G I).card = ∑ x ∈ I, G.degree x := by
  have he : incidentEdges G I = I.biUnion (fun x ↦ G.incidenceFinset x) := by
    ext e
    simp only [incidentEdges,mem_filter,mem_biUnion,incidenceFinset_eq_filter]
    grind
  have hd : (I : Set V).PairwiseDisjoint (fun x ↦ G.incidenceFinset x) := by
    intro x hx y hy hne
    refine disjoint_left.mpr fun e he hf ↦ ?_
    change e ∈ G.incidenceFinset x at he
    change e ∈ G.incidenceFinset y at hf
    rw [incidenceFinset_eq_filter,mem_filter] at he hf
    obtain ⟨z,hz⟩ := Sym2.mem_iff_exists.mp he.2
    have hh := hf.2
    rw [hz,Sym2.mem_iff] at hh
    have hyz := hh.resolve_left hne.symm
    rw [hz,← hyz] at he
    exact hi x hx y hy (mem_edgeFinset.mp he.1)
  rw [he,card_biUnion hd]
  exact sum_congr rfl fun _ _ ↦ card_incidenceFinset_eq_degree _ _

/-- Lemma 2.5, counting edges rather than vertex incidences and using
the ceiling at the square root. -/
theorem full_compression (h : IndependentBound G I a) (ha : 0 < a) :
    let t := (incidentEdges G I).card
    ∃ H, IndependentBound H I a ∧ AgreesOutside I H G ∧
      (∀ L ≤ H, IsLinearForest L →
        ((incidentEdges L I).card : ℝ) ≤ 4 * (t : ℝ) / a + 4 * ⌈√(t : ℝ)⌉₊) ∧
      ∀ {q : ℕ} (F : Fin q → SimpleGraph V), Partitions H F →
        ∃ F', Partitions G F' ∧ ∀ i, MatchesOutside I (F' i) (F i) := by
  intro t
  obtain ⟨H,hh,hc⟩ := compress_independent h ha
  refine ⟨H,hh.toIndependentBound,hh.agree,fun L hl hp ↦ ?_,?_⟩
  · have ht : t = ∑ x ∈ I, G.degree x := incidentEdges_card h.indep
    let r := ⌈√(t:ℝ)⌉₊
    have hr : t ≤ r * r := by
      have hh : (t:ℝ) ≤ (r:ℝ)^2 := (Real.sqrt_le_left (by positivity)).mp (Nat.le_ceil _)
      rw [sq] at hh
      exact_mod_cast hh
    have he := hc r (ht ▸ hr) L hl hp
    rw [← ht] at he
    rw [incidentEdges_card (fun x hx y hy he ↦ hh.indep x hx y hy (hl he))]
    refine (Nat.cast_le.mpr he).trans ?_
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact add_le_add (by simpa using (Nat.cast_div_le (α := ℝ) (m := 4*t) (n := a))) le_rfl
  · intro q F hf
    obtain ⟨F',hp,hm⟩ := hh.reverse F hf
    exact ⟨F',hp,fun i ↦ (hm i).matches⟩

end LinearArboricity
