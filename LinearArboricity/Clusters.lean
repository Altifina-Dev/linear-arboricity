import LinearArboricity.ClusterGrowth

/-!
Lemma 2.3 of Songling v44. A family consists of pairs (cluster, core).
Minimizing the number of uncovered vertices allows both kinds of step in the
paper, since the strengthened cut bound is preserved when a cluster grows.
-/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cluster
universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {d : ℕ} {θ β ρ : ℝ}
  {A : Finset (Finset V)} {S T : Finset (Finset V × Finset V)}

/-- The residual vertex set W. -/
noncomputable def free (S : Finset (Finset V × Finset V)) : Finset V :=
  univ.filter fun v => ∀ P ∈ S, v ∉ P.1

@[simp] lemma mem_free {x : V} : x ∈ free S ↔ ∀ P ∈ S, x ∉ P.1 := by
  simp [free]

structure Prescribed (G : SimpleGraph V) (d : ℕ) (θ β ρ : ℝ) (A : Finset (Finset V)) : Prop where
  disjoint : (A : Set (Finset V)).PairwiseDisjoint id
  nonempty : ∀ X ∈ A, X.Nonempty
  small : ∀ X ∈ A, (X.card : ℝ) ≤ (1 + θ) * d
  minimum : ∀ X ∈ A, ∀ x ∈ X, (1 - ρ) * d < (degIn G X x : ℝ)
  cut : ∀ X ∈ A, (cutSize G X : ℝ) < (1 - β) * d

/-- Conclusions (1)–(4), with the stronger estimate from the growth argument. -/
structure Selection (G : SimpleGraph V) (d : ℕ) (θ β ρ : ℝ)
    (S : Finset (Finset V × Finset V)) : Prop where
  disjoint : (S : Set (Finset V × Finset V)).PairwiseDisjoint Prod.fst
  part : ∀ P ∈ S, Part G d θ β ρ P.1 P.2
  outside : ∀ x ∈ free S, ∀ P ∈ S, (degIn G P.1 x : ℝ) < (1 - β) * d
  sparse : ∀ Y ⊆ free S, (Y.card : ℝ) ≤ (1 + θ) * d → Sparse G d ρ Y

private structure Admissible (G : SimpleGraph V) (d : ℕ) (θ β ρ : ℝ)
    (A : Finset (Finset V)) (S : Finset (Finset V × Finset V)) : Prop where
  disjoint : (S : Set (Finset V × Finset V)).PairwiseDisjoint Prod.fst
  part : ∀ P ∈ S, Part G d θ β ρ P.1 P.2
  prescribed : ∀ X ∈ A, (X, X) ∈ S

private lemma initial (h : Bounds G d θ β ρ) (ha : Prescribed G d θ β ρ A) :
    Admissible G d θ β ρ A (A.image fun X => (X, X)) := by
  refine ⟨?_, ?_, fun X hx => mem_image.mpr ⟨X, hx, rfl⟩⟩
  · intro P hp Q hq hne
    obtain ⟨X, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨Y, hy, rfl⟩ := mem_image.mp hq
    exact ha.disjoint hx hy (fun e => hne (by rw [e]))
  · intro P hp
    obtain ⟨X, hx, rfl⟩ := mem_image.mp hp
    exact part_of_prescribed h (ha.nonempty X hx) (ha.small X hx) (ha.minimum X hx)

private lemma Admissible.adjoin (hs : Admissible G d θ β ρ A S) {U K : Finset V}
    (hu : U ⊆ free S) (hp : Part G d θ β ρ U K) :
    Admissible G d θ β ρ A (insert (U, K) S) := by
  have hd : ∀ P ∈ S, Disjoint U P.1 :=
    fun P hP => disjoint_left.mpr fun _ hx => mem_free.mp (hu hx) P hP
  refine ⟨?_, ?_, fun X hx => mem_insert_of_mem (hs.prescribed X hx)⟩
  · intro P hP Q hQ hne
    rcases mem_insert.mp hP with rfl | hp'
    · rcases mem_insert.mp hQ with rfl | hq'
      · exact (hne rfl).elim
      · exact hd _ hq'
    · rcases mem_insert.mp hQ with rfl | hq'
      · exact (hd _ hp').symm
      · exact hs.disjoint hp' hq' hne
  · intro P hP
    rcases mem_insert.mp hP with rfl | hp'
    · exact hp
    · exact hs.part _ hp'

private lemma Admissible.erase (hs : Admissible G d θ β ρ A S)
    {P : Finset V × Finset V} (hne : ∀ X ∈ A, (X, X) ≠ P) :
    Admissible G d θ β ρ A (S.erase P) := by
  refine ⟨?_, fun Q hq => hs.part Q (mem_of_mem_erase hq), fun X hx =>
    mem_erase.mpr ⟨hne X hx, hs.prescribed X hx⟩⟩
  intro Q hQ R hR hne'
  exact hs.disjoint (mem_of_mem_erase hQ) (mem_of_mem_erase hR) hne'

private lemma fewer_free {x : V} (hx : x ∈ free S) (hnew : x ∉ free T)
    (hsub : free T ⊆ free S) : (free T).card < (free S).card :=
  card_lt_card ⟨hsub, fun h => hnew (h hx)⟩

private lemma maximal_sparse (h : Bounds G d θ β ρ) (hs : Admissible G d θ β ρ A S)
    (hm : ∀ T, Admissible G d θ β ρ A T → (free S).card ≤ (free T).card)
    (Y : Finset V) (hy : Y ⊆ free S) (hc : (Y.card : ℝ) ≤ (1 + θ) * d) :
    Sparse G d ρ Y := by
  by_contra hn
  have hp := part_core h hc hn
  have hu := Subset.trans (core_subset G d ρ Y) hy
  obtain ⟨x, hx⟩ := hp.core_nonempty h
  apply (hm _ (hs.adjoin hu hp)).not_gt
  apply fewer_free (hu hx)
  · exact fun hz => mem_free.mp hz _ (mem_insert_self _ _) hx
  · intro v hv
    exact mem_free.mpr fun P hP => mem_free.mp hv P (mem_insert_of_mem hP)

private lemma maximal_outside (h : Bounds G d θ β ρ) (ha : Prescribed G d θ β ρ A)
    (hs : Admissible G d θ β ρ A S)
    (hm : ∀ T, Admissible G d θ β ρ A T → (free S).card ≤ (free T).card)
    (w : V) (hw : w ∈ free S) (P : Finset V × Finset V) (hp : P ∈ S) :
    (degIn G P.1 w : ℝ) < (1 - β) * d := by
  by_contra! hneigh
  have hn := mem_free.mp hw P hp
  have hne : ∀ X ∈ A, (X, X) ≠ P := by
    intro X hx he
    have hu : X = P.1 := congrArg Prod.fst he
    have ha' := ha.cut X hx
    rw [hu] at ha'
    have hcut : (degIn G P.1 w : ℝ) ≤ cutSize G P.1 := by
      exact_mod_cast degIn_le_cutSize G P.1 hn
    exact ha'.not_ge (hneigh.trans hcut)
  have hu : insert w P.1 ⊆ free (S.erase P) := by
    intro v hv
    refine mem_free.mpr fun Q hq => ?_
    obtain ⟨hqne, hqs⟩ := mem_erase.mp hq
    rcases mem_insert.mp hv with rfl | hv'
    · exact mem_free.mp hw Q hqs
    · exact disjoint_left.mp (hs.disjoint hp hqs hqne.symm) hv'
  have hg := (hs.part P hp).grow h hn hneigh
  apply (hm _ ((hs.erase hne).adjoin hu hg)).not_gt
  apply fewer_free hw
  · exact fun hz => mem_free.mp hz _ (mem_insert_self _ _) (mem_insert_self _ _)
  · intro v hv
    refine mem_free.mpr fun Q hq => ?_
    by_cases he : Q = P
    · subst Q
      exact fun he' => mem_free.mp hv _ (mem_insert_self _ _) (mem_insert_of_mem he')
    · exact mem_free.mp hv Q (mem_insert_of_mem (mem_erase.mpr ⟨he, hq⟩))

/-- v44 Lemma 2.3, including the prescribed clusters in (5). -/
theorem exists_clusters_with (h : Bounds G d θ β ρ) (ha : Prescribed G d θ β ρ A) :
    ∃ S, Selection G d θ β ρ S ∧ ∀ X ∈ A, (X, X) ∈ S := by
  let B := univ.filter (Admissible G d θ β ρ A)
  have hb : ∀ T, T ∈ B ↔ Admissible G d θ β ρ A T := by simp [B]
  have hne : B.Nonempty := ⟨_, (hb _).mpr (initial h ha)⟩
  obtain ⟨S, hS, hmin⟩ := exists_min_image B (fun T => (free T).card) hne
  have hs := (hb _).mp hS
  have hm : ∀ T, Admissible G d θ β ρ A T → (free S).card ≤ (free T).card :=
    fun T ht => hmin T ((hb _).mpr ht)
  exact ⟨S, ⟨hs.disjoint, hs.part, maximal_outside h ha hs hm, maximal_sparse h hs hm⟩,
    hs.prescribed⟩

/-- The case used in Theorem 1.2. The argument works even without a lower bound on θ. -/
theorem exists_clusters (hreg : G.IsRegularOfDegree d) (hd : 0 < d)
    (hθ : θ < 1 / 10) (hβ : 0 < β) (hβ' : β ≤ 1 / 10)
    (hρ : 0 < ρ) (hρ' : ρ ≤ β ^ 2 / 9) : ∃ S, Selection G d θ β ρ S := by
  have h : Bounds G d θ β ρ := ⟨hreg, hd, hθ, hβ, hβ', hρ, hρ'⟩
  have ha : Prescribed G d θ β ρ ∅ := by
    constructor <;> simp
  obtain ⟨S, hs, _⟩ := exists_clusters_with h ha
  exact ⟨S, hs⟩

end LinearArboricity.Cluster
