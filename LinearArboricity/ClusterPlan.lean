import LinearArboricity.Assembly
import LinearArboricity.ClusterFamily
import LinearArboricity.ClusterColoring
import Mathlib.Tactic.Choose

/-! Joint choices for the different clusters, and the resulting family of
receiver constraints in Step 2. -/

open scoped Classical
open Finset

namespace LinearArboricity.Cluster
universe u

abbrev Pair (V : Type u) := Finset V × Finset V

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {d : ℕ} {θ ρ : ℝ} {t : ℕ → ℝ}
  {S R : Finset (Pair V)} {D : Pair V → Finset V} {s : Pair V → ℕ}
  {M : Pair V → V → Finset V}

noncomputable def need (G : SimpleGraph V) (S : Finset (Pair V)) (d : ℕ) (P : Pair V) :=
  demand G d (S.image Prod.fst) P.1

/-- R consists of the clusters that require selected edges. -/
structure Plan (G : SimpleGraph V) (S : Finset (Pair V)) (d : ℕ) (θ : ℝ) (t : ℕ → ℝ)
    (D : Pair V → Finset V) (s : Pair V → ℕ) (M : Pair V → V → Finset V)
    (R : Finset (Pair V)) : Prop where
  blocks : ∀ P ∈ S, 0 < need G S d P →
    Block G (free S) P.2 (D P) d (need G S d P) (s P) θ
  inactive : ∀ P ∈ S, need G S d P = 0 → D P = ∅
  active : ∀ P ∈ R, P ∈ S ∧ 0 < need G S d P
  selected : ∀ P ∈ R, Selected G (free S) (D P) (M P) d (s P) θ (t (s P))
  stars : ∀ P ∈ S, P ∉ R → need G S d P ≤ (stars G (free S) (D P) (t (s P))).card

lemma exists_plan (h : SelectedAtClusters G S d θ t) :
    ∃ D s M R, Plan G S d θ t D s M R := by
  have hh : ∀ P ∈ S, ∃ E n, (need G S d P = 0 → E = (∅ : Finset V)) ∧
      (0 < need G S d P → Block G (free S) P.2 E d (need G S d P) n θ ∧
      (need G S d P ≤ (stars G (free S) E (t n)).card ∨
       ∃ L, Selected G (free S) E L d n θ (t n))) := by
    intro P hp
    by_cases hn : 0 < need G S d P
    · obtain ⟨E, n, hb, hcases⟩ := h P.1 P.2 hp hn
      exact ⟨E, n, fun e => (hn.ne' e).elim, fun _ => ⟨hb, hcases⟩⟩
    · exact ⟨∅, 0, fun _ => rfl, fun hn' => (hn hn').elim⟩
  choose! D s h0 h1 using hh
  let R := S.filter fun P => (stars G (free S) (D P) (t (s P))).card < need G S d P
  have ha : ∀ P ∈ R, P ∈ S ∧ 0 < need G S d P := by
    intro P hp
    obtain ⟨hS, hn⟩ := mem_filter.mp hp
    exact ⟨hS, lt_of_le_of_lt (Nat.zero_le _) hn⟩
  have he : ∀ P ∈ R, ∃ L, Selected G (free S) (D P) L d (s P) θ (t (s P)) := by
    intro P hp
    exact (h1 P (ha P hp).1 (ha P hp).2).2.resolve_left (mem_filter.mp hp).2.not_ge
  choose! M hm using he
  exact ⟨D, s, M, R, fun P hp hn => (h1 P hp hn).1, h0, ha, hm,
    fun P hp hx => le_of_not_gt fun hn => hx (mem_filter.mpr ⟨hp, hn⟩)⟩

lemma Plan.subset (p : Plan G S d θ t D s M R) (hs : Selection G d θ (θ / 2) ρ S)
    {P : Pair V} (hp : P ∈ S) : D P ⊆ P.1 := by
  rcases Nat.eq_zero_or_pos (need G S d P) with hn | hn
  · rw [p.inactive P hp hn]
    exact empty_subset _
  · exact Subset.trans (p.blocks P hp hn).subset (hs.part P hp).subset

lemma Plan.disjoint (p : Plan G S d θ t D s M R) (hs : Selection G d θ (θ / 2) ρ S) :
    (R : Set (Pair V)).PairwiseDisjoint D := by
  intro P hp Q hq hne
  have hp' := (p.active P hp).1
  have hq' := (p.active Q hq).1
  exact (hs.disjoint hp' hq' hne).mono (p.subset hs hp') (p.subset hs hq')

lemma Selection.degree_out (hs : Selection G d θ (θ / 2) ρ S) (ht : θ ≤ 1 / 10)
    (hreg : G.IsRegularOfDegree d) {P : Pair V} (hp : P ∈ S) {x : V} (hx : x ∈ P.1) :
    5 * degIn G (free S) x ≤ d := by
  have hsub : G.neighborFinset x ∩ free S ⊆ G.neighborFinset x \ P.1 := by
    intro w hw
    obtain ⟨ha, hm⟩ := mem_inter.mp hw
    exact mem_sdiff.mpr ⟨ha, mem_free.mp hm P hp⟩
  have hle : (degIn G (free S) x : ℝ) ≤ (G.neighborFinset x \ P.1).card := by
    exact_mod_cast card_le_card hsub
  have he := (degIn_add_out G P.1 x).trans (hreg x)
  have he' : (degIn G P.1 x : ℝ) + (G.neighborFinset x \ P.1).card = d := by
    exact_mod_cast he
  have hh : 5 * (degIn G (free S) x : ℝ) ≤ d := by
    linarith only [hle, he', (hs.part P hp).minimum x hx, Nat.cast_nonneg (α := ℝ) d,
      mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg d)]
  exact_mod_cast hh

/-- All constraints are supported on W. The sizes are at most d² and the
multiplicities at most d, both within the d³ limit. -/
lemma Plan.valid_family (p : Plan G S d θ t D s M R) (hs : Selection G d θ (θ / 2) ρ S)
    (ht : θ ≤ 1 / 10) (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    let A := family R (free S) D M d ((d : ℝ) ^ (0.04 : ℝ))
    ExteriorFamily A d ∧ ∀ U ∈ A, U ⊆ free S := by
  intro A
  have hsize : ∀ P ∈ R, (D P).card ≤ 2 * d :=
    fun P hp => (p.blocks P (p.active P hp).1 (p.active P hp).2).small
  have hdeg : ∀ P ∈ R, ∀ v ∈ D P, 2 * degIn G (free S) v ≤ d := by
    intro P hp v hv
    have hu := (p.active P hp).1
    have h := hs.degree_out ht hreg hu (p.subset hs hu hv)
    omega
  have hl (U) (hu : U ∈ A) := family_size hreg p.selected hsize hdeg hu
  refine ⟨⟨fun U hu => ⟨(hl U hu).2.1, (hl U hu).2.2.trans ?_⟩, fun v =>
    (family_overlap hreg p.selected (p.disjoint hs) v).trans ?_⟩, fun U hu => (hl U hu).1⟩
  · exact Nat.pow_le_pow_right hd (by decide)
  · simpa using Nat.pow_le_pow_right hd (show 1 ≤ 3 by decide)

end LinearArboricity.Cluster
