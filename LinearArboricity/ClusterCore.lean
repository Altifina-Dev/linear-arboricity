import LinearArboricity.ClusterCounts
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The estimates behind the cluster selection lemma of v44. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cluster
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {d : ℕ} {θ β ρ : ℝ}

structure Bounds (G : SimpleGraph V) (d : ℕ) (θ β ρ : ℝ) : Prop where
  regular : G.IsRegularOfDegree d
  degree_pos : 0 < d
  theta : θ < 1 / 10
  beta_pos : 0 < β
  beta : β ≤ 1 / 10
  rho_pos : 0 < ρ
  rho : ρ ≤ β ^ 2 / 9

lemma Bounds.dpos (h : Bounds G d θ β ρ) : (0 : ℝ) < d := by
  exact_mod_cast h.degree_pos

lemma Bounds.root (h : Bounds G d θ β ρ) : 3 * √ρ ≤ β := by
  have hb := h.beta_pos
  have hr : √ρ ≤ β / 3 := (Real.sqrt_le_left (by positivity)).mpr (by linarith only [h.rho])
  linarith only [hr]

lemma Bounds.root_lt (h : Bounds G d θ β ρ) : √ρ < 1 := by
  linarith only [h.root, h.beta]

lemma Bounds.rho_le_root (h : Bounds G d θ β ρ) : ρ ≤ √ρ := by
  have e := mul_le_mul_of_nonneg_left h.root_lt.le (Real.sqrt_nonneg ρ)
  simpa [Real.mul_self_sqrt h.rho_pos.le] using e

/-- Twice the edge count is used to express the density condition. -/
def Sparse (G : SimpleGraph V) (d : ℕ) (ρ : ℝ) (X : Finset V) : Prop :=
  2 * ((G.induce (X : Set V)).edgeFinset.card : ℝ) ≤ (1 - ρ) * d * X.card

lemma sparse_iff (G : SimpleGraph V) (d : ℕ) (ρ : ℝ) (X : Finset V) :
    Sparse G d ρ X ↔ ∑ x ∈ X, (degIn G X x : ℝ) ≤ (1 - ρ) * d * X.card := by
  rw [Sparse, ← Nat.cast_sum, sum_degIn_eq_twice_edges]
  simp

/-- Keep vertices with small external degree relative to the original dense set. -/
noncomputable def core (G : SimpleGraph V) (d : ℕ) (ρ : ℝ) (X : Finset V) : Finset V :=
  X.filter fun x => (1 - √ρ) * d ≤ degIn G X x

lemma core_subset (G : SimpleGraph V) (d : ℕ) (ρ : ℝ) (X : Finset V) :
    core G d ρ X ⊆ X := filter_subset _ _

lemma core_of_min_degree (h : Bounds G d θ β ρ) {X : Finset V}
    (hmin : ∀ x ∈ X, (1 - ρ) * d < (degIn G X x : ℝ)) : core G d ρ X = X := by
  apply filter_eq_self.mpr
  intro x hx
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left h.rho_le_root 1)
    h.dpos.le).trans (hmin x hx).le

lemma external_add (h : Bounds G d θ β ρ) (X : Finset V) (x : V) :
    (degIn G X x : ℝ) + (G.neighborFinset x \ X).card = d := by
  exact_mod_cast (degIn_add_out G X x).trans (h.regular x)

lemma cut_of_dense (h : Bounds G d θ β ρ) {X : Finset V} (hx : ¬ Sparse G d ρ X) :
    (cutSize G X : ℝ) < ρ * d * X.card := by
  rw [sparse_iff, not_le] at hx
  have e := congrArg (fun n : ℕ => (n : ℝ)) (sum_degIn_add_cutSize G h.regular X)
  push_cast at e
  linarith only [e, hx]

lemma size_of_dense (h : Bounds G d θ β ρ) {X : Finset V} (hx : ¬ Sparse G d ρ X) :
    (1 - √ρ) * d < (X.card : ℝ) := by
  rw [sparse_iff, not_le] at hx
  by_contra! hsmall
  have hu : ∀ x ∈ X, (degIn G X x : ℝ) ≤ (1 - ρ) * d := by
    intro x _
    have hc : (degIn G X x : ℝ) ≤ X.card := by exact_mod_cast degIn_le_card G X x
    exact hc.trans (hsmall.trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_left h.rho_le_root 1) h.dpos.le))
  exact hx.not_ge (by simpa [mul_comm] using sum_le_sum hu)

lemma core_loss (h : Bounds G d θ β ρ) {X : Finset V} (hx : ¬ Sparse G d ρ X) :
    ((X \ core G d ρ X).card : ℝ) ≤ √ρ * X.card := by
  have hp := Real.sqrt_pos.mpr h.rho_pos
  have hs : ∀ x ∈ X \ core G d ρ X, √ρ * d ≤ ((G.neighborFinset x \ X).card : ℝ) := by
    intro x hmem
    obtain ⟨hu, hn⟩ := mem_sdiff.mp hmem
    have hl : (degIn G X x : ℝ) < (1 - √ρ) * d :=
      lt_of_not_ge fun hg => hn (mem_filter.mpr ⟨hu, hg⟩)
    linarith only [hl, external_add h X x]
  have hsum : ((X \ core G d ρ X).card : ℝ) * (√ρ * d) ≤ cutSize G X := by
    rw [cutSize, Nat.cast_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s := X)
      (t := core G d ρ X)) (fun _ _ _ => Nat.cast_nonneg _))
    simpa using sum_le_sum hs
  apply le_of_mul_le_mul_right _ (mul_pos hp h.dpos)
  have he : √ρ * √ρ = ρ := Real.mul_self_sqrt h.rho_pos.le
  exact hsum.trans ((cut_of_dense h hx).le.trans (by
    linarith only [congrArg (fun z : ℝ => z * d * X.card) he]))

lemma core_lower (h : Bounds G d θ β ρ) {X : Finset V} (hx : ¬ Sparse G d ρ X) :
    (1 - 2 * √ρ) * d ≤ ((core G d ρ X).card : ℝ) := by
  have hsplit : ((X \ core G d ρ X).card : ℝ) + (core G d ρ X).card = X.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (core_subset G d ρ X)
  have hm := mul_le_mul_of_nonneg_left (size_of_dense h hx).le (sub_nonneg.mpr h.root_lt.le)
  linarith only [hsplit, core_loss h hx, hm, mul_nonneg (sq_nonneg (√ρ)) h.dpos.le]

lemma core_out (h : Bounds G d θ β ρ) {X : Finset V}
    (hs : (X.card : ℝ) ≤ (1 + θ) * d) (hx : ¬ Sparse G d ρ X)
    {x : V} (hv : x ∈ core G d ρ X) :
    ((G.neighborFinset x \ core G d ρ X).card : ℝ) ≤ 3 * √ρ * d := by
  have h1 := (mem_filter.mp hv).2
  have h2 : (degIn G X x : ℝ) ≤ degIn G (core G d ρ X) x + ((X \ core G d ρ X).card : ℝ) := by
    exact_mod_cast degIn_le_add_sdiff G X (core G d ρ X) x
  have hu : (X.card : ℝ) ≤ 2 * d :=
    hs.trans (mul_le_mul_of_nonneg_right (by linarith only [h.theta]) h.dpos.le)
  have h3 := (core_loss h hx).trans (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _))
  linarith only [h1, h2, h3, external_add h (core G d ρ X) x]

end LinearArboricity.Cluster
