import LinearArboricity.Choice
import LinearArboricity.ChoiceDecode
import LinearArboricity.ChoiceIteration

/-!
# Reduction of the single-edge list theorem to two sampling steps

The first step needs only degree bounds on the retained triples. The second
is one round on a general three-uniform hypergraph, with no path structure.
-/

open scoped Classical
open Finset SimpleGraph Real

namespace LinearArboricity.Cycles

open Nibble

attribute [local instance 2500] pointDec

universe u

variable {V I : Type u} [Fintype V] [Fintype I] {n : ℕ} {M : SimpleGraph V}
    {A T : Fin n → SimpleGraph V} {w : Fin n → ℝ} {C : I → Finset (Fin n)} {m : I → ℝ}
    {h μ d : ℝ}

/-- The output of §6.2 Step 1, recording the degrees after the restriction. -/
structure Restriction (M : SimpleGraph V) (A T : Fin n → SimpleGraph V)
    (r : V → ℕ) (h μ d : ℝ) : Prop where
  lower : h^20 ≤ d
  upper : h^10 * d ≤ μ
  subset : ∀ j, T j ≤ A j
  ranked : Ranked M T r
  labels_low : ∀ j, (1 - 1 / h^6) * d ≤ ((T j).edgeFinset.card : ℝ)
  labels_high : ∀ j, ((T j).edgeFinset.card : ℝ) ≤ (1 + 1 / h^6) * d
  ends : ∀ x, ((∑ j, (T j).degree x : ℕ) : ℝ) ≤ (1 + 1 / h^6) * d

def RankRestriction : Prop :=
  ∃ H : ℝ, ∀ h μ : ℝ, H ≤ h → h^50 ≤ μ → μ ≤ exp h →
    ∀ (V : Type u) [Fintype V] [Nonempty V] (n : ℕ) (M : SimpleGraph V)
      (A : Fin n → SimpleGraph V) (w : Fin n → ℝ)
      (I : Type u) [Fintype I] (C : I → Finset (Fin n)) (m : I → ℝ),
      RankData M A w C m h μ → ∃ T r d, Restriction M A T r h μ d

variable {r : V → ℕ}

theorem Restriction.setup (s : Restriction M A T r h μ d) (a : RankData M A w C m h μ) :
    Setup vertices (triples T) (fun i ↦ labels V (C i)) m h d := by
  refine ⟨fun _ ↦ triple_card _, pair_bound
    (fun i j hij ↦ (a.separate hij).mono (edgeSet_mono (s.subset i)) (edgeSet_mono (s.subset j)))
    (fun j x ↦ (degree_le_of_le (s.subset j)).trans (a.pair j x)), ?_,
    fun i ↦ by simpa only [labels_card] using a.size i,
    fun i ↦ by simpa only [labels_card] using a.controls i, ?_⟩
  · intro x
    cases x with
    | inl j => simpa only [label_control] using a.occurs j
    | inr z => simp [le_of_lt (exp_pos h)]
  · intro i hi
    have hc : (C i).Nonempty := card_pos.mp (by rw [← labels_card (V := V)]; exact card_pos.mpr hi)
    exact s.upper.trans (a.scale i hc)

omit [Fintype I] in
theorem Restriction.bounds (s : Restriction M A T r h μ d) (C : I → Finset (Fin n)) :
    Bounds vertices (triples T) (fun i ↦ labels V (C i)) d (1 / h^6) := by
  constructor
  · intro x
    cases x with
    | inl j => rw [label_degree]; exact s.labels_high j
    | inr z => rw [path_degree]; exact s.ends z
  · intro i x hx
    cases x with
    | inl j => rw [label_degree]; exact s.labels_low j
    | inr z => exact False.elim (path_control hx)

theorem rank_matching_of_rounds (first : RankRestriction.{u}) (step : OneRound.{u}) :
    RankMatching.{u} := by
  obtain ⟨H, run⟩ := first
  obtain ⟨K, finish⟩ := matching_of_one_round step
  refine ⟨max H (max K 1), ?_⟩
  intro h μ hh hm he V fV nV n M A w I fI C m a
  obtain ⟨hH, hK, h₁⟩ := (max_le_iff.mp hh).imp_right max_le_iff.mp
  obtain ⟨T, r, d, s⟩ := run h μ hH hm he V n M A w I C m a
  have hd : d ≤ exp h := by
    have hn : 0 ≤ d := (pow_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans h₁) _).trans s.lower
    exact (le_mul_of_one_le_left hn (one_le_pow₀ h₁)).trans (s.upper.trans he)
  obtain ⟨P, hs, p, hm'⟩ := finish h d hK s.lower hd _ _ _ _ _ _ _ (s.setup a) (s.bounds C)
  obtain ⟨B, hb⟩ := p.pack hs s.subset s.ranked a.matching a.separate
  exact ⟨_, B, hb, fun i ↦ by rw [missed_card]; exact hm' i⟩

theorem list_theorem_of_rounds (first : RankRestriction.{u}) (step : OneRound.{u}) :
    ListTheorem.{u} :=
  list_theorem_of_rank_matching (rank_matching_of_rounds first step)

end LinearArboricity.Cycles
