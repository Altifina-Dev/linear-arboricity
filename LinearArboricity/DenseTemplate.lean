import LinearArboricity.DenseColors
import LinearArboricity.DenseReduction

/-! The numerical and graph reduction to the 22-layer template of v44 §5.
The remaining input is the decomposition at the template parameters. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense

universe u

/-- Among any six successive integers one is coprime to 30. -/
lemma layer_width {n : ℕ} (hn : 44 ≤ n) :
    ∃ m : ℕ, 0 < m ∧ m % 2 = 0 ∧ Nat.Coprime (m / 2) 30 ∧ 22 * m ≤ n ∧ n ≤ 22 * m + 308 := by
  let b := (n - 44) / 1320
  have hb : 1320 * b + 44 ≤ n ∧ n < 1320 * b + 1364 := by unfold b; omega
  have he : ∃ r : ℕ, 0 < r ∧ 44 * r ≤ n ∧ n ≤ 44 * r + 308 ∧
      (r % 30 = 1 ∨ r % 30 = 7 ∨ r % 30 = 11 ∨ r % 30 = 13 ∨ r % 30 = 17 ∨
       r % 30 = 19 ∨ r % 30 = 23 ∨ r % 30 = 29) := by
    by_cases h : n < 1320 * b + 308
    · exact ⟨30 * b + 1, by omega⟩
    by_cases h : n < 1320 * b + 484
    · exact ⟨30 * b + 7, by omega⟩
    by_cases h : n < 1320 * b + 572
    · exact ⟨30 * b + 11, by omega⟩
    by_cases h : n < 1320 * b + 748
    · exact ⟨30 * b + 13, by omega⟩
    by_cases h : n < 1320 * b + 836
    · exact ⟨30 * b + 17, by omega⟩
    by_cases h : n < 1320 * b + 1012
    · exact ⟨30 * b + 19, by omega⟩
    by_cases h : n < 1320 * b + 1276
    · exact ⟨30 * b + 23, by omega⟩
    exact ⟨30 * b + 29, by omega⟩
  obtain ⟨r, hr, hfit, hgap, hmod⟩ := he
  refine ⟨2 * r, by omega, by omega, ?_, by omega, by omega⟩
  rw [show 2 * r / 2 = r by omega, Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec]
  rcases hmod with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

variable {V : Type u} [Fintype V] {H : SimpleGraph V} {q m n N : ℕ} {U : Finset V}
  {T I : Fin q → Finset V} {p : Fin q → V → V} {γ β μ : ℝ}

/-- The residual one-pair assertion after removing exceptional colors.
The right sides of the three support and density bounds all use the layer
width m, as in the display immediately before the batches are defined. -/
def TemplateLemma (V : Type u) [Fintype V] (N : ℕ) (μ : ℝ) : Prop :=
  ∀ (m : ℕ), N ≤ m → 0 < m → m % 2 = 0 → Nat.Coprime (m / 2) 30 →
    ∀ (H : SimpleGraph V) (U : Finset V) (q : ℕ) (T I : Fin q → Finset V) (p : Fin q → V → V),
    q = 11 * m → Valid H U T I p → (∀ i, (T i).card = 2) →
    22 * m ≤ U.card → (U.card : ℝ) ≤ 22 * m + μ * m →
    (∀ i, ((T i ∪ I i).card : ℝ) ≤ μ * m) →
    (∀ v ∈ U, (load T I v : ℝ) ≤ μ * m) →
    (∀ v ∈ U, (U.card : ℝ) ≤ H.degree v + μ * m) → Solved H T I U p

omit [Fintype V] in
private lemma choose_width (hn : 23 * N ≤ U.card) (hc : Scale U q γ)
    (hl : 308 ≤ γ * U.card) (hγ : 200 * γ ≤ β) :
    ∃ m : ℕ, N ≤ m ∧ 0 < m ∧ m % 2 = 0 ∧ Nat.Coprime (m / 2) 30 ∧
      22 * m ≤ U.card ∧ 11 * m ≤ q ∧ (U.card : ℝ) ≤ (22 + β) * m ∧
      5 * γ * U.card ≤ β * m := by
  have hg : γ ^ 2 ≤ γ := by nlinarith only [hc.positive, hc.small]
  have hg' := mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg U.card)
  have he := mul_le_mul_of_nonneg_right hc.small (Nat.cast_nonneg U.card)
  have h44 : 44 ≤ min U.card (2 * q) := by
    have hu : (44 : ℝ) ≤ U.card := by linarith only [hl, he]
    have hq : (44 : ℝ) ≤ 2 * q := by linarith only [hl, he, hg', hc.q_lower]
    exact le_min (by exact_mod_cast hu) (by exact_mod_cast hq)
  obtain ⟨m, hm, heven, hco, hfit, hgap⟩ := layer_width h44
  have hgap' : (U.card : ℝ) ≤ 22 * m + 2 * γ * U.card := by
    rcases le_total U.card (2 * q) with h | h
    · rw [min_eq_left h] at hgap
      have hh : (U.card : ℝ) ≤ 22 * m + 308 := by exact_mod_cast hgap
      linarith only [hh, hl]
    · rw [min_eq_right h] at hgap
      have hh : 2 * (q : ℝ) ≤ 22 * m + 308 := by exact_mod_cast hgap
      linarith only [hh, hl, hg', hc.q_lower]
  have h23 : (U.card : ℝ) ≤ 23 * m := by linarith only [hgap', he, Nat.cast_nonneg (α := ℝ) m]
  have h23' : U.card ≤ 23 * m := by exact_mod_cast h23
  have hs : 5 * γ * U.card ≤ β * m := by
    have hle : 115 * γ ≤ β := by linarith only [hγ, hc.positive]
    linarith only [mul_le_mul_of_nonneg_left h23 hc.positive.le,
      mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg m)]
  exact ⟨m, by omega, hm, heven, hco, by omega, by omega, by linarith only [hgap', hs, hl], hs⟩

theorem one_pair_of_template (hl : TemplateLemma V N μ)
    (hp : 0 < γ) (hs : γ ≤ 1 / 100) (hγ : 200 * γ ≤ β) (hb : 3 * β ≤ 1)
    (hμ : 3 * β ≤ μ) {D : ℕ} (hD : 308 / γ ≤ D) :
    OnePairLemma V (max (23 * N) D) (γ ^ 2) := by
  intro H U q T I p hn _ hv ht hd hsup
  obtain ⟨hn', hd'⟩ := max_le_iff.mp hn
  have hlarge : 308 ≤ γ * U.card := by
    rw [mul_comm, ← div_le_iff₀ hp]
    exact hD.trans (by exact_mod_cast hd')
  have hu : 0 < U.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero] at hlarge
    norm_num at hlarge
  obtain ⟨hc, hsp⟩ := hv.initialize hu hp hs (by linarith only [hlarge]) hsup hd
  obtain ⟨m, hm, hm', hev, hco, hfit, hq, hex, hlight⟩ := choose_width hn' hc hlarge hγ
  have hr : Room U T I m β := by
    refine ⟨hm', hfit, hex, hb, ht, ?_, fun v hv' => (hsp.light v hv').trans hlight⟩
    intro i
    have hg : γ ^ 2 ≤ 5 * γ := by nlinarith only [hp, hs]
    exact (hsup i).trans ((mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _)).trans hlight)
  refine remove_colors hv hr hq ?_
  intro k J A B r hk hvalid hroom
  have hle := mul_le_mul_of_nonneg_right (show β ≤ μ by linarith only [hp, hγ, hμ])
    (Nat.cast_nonneg m)
  refine hl m hm hm' hev hco J U k A B r hk hvalid hroom.terms hfit ?_
    (fun i => (hroom.supports i).trans hle) (fun v hx => (hroom.light v hx).trans hle) ?_
  · linarith only [hex, hle]
  · intro v hx
    exact (hvalid.remaining_degree hroom hk.ge hx).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg m)))

def TemplateLayouts : Prop :=
  ∃ μ : ℝ, 0 < μ ∧ ∃ N : ℕ, ∀ (V : Type u) [Fintype V] [Nonempty V],
    TemplateLemma V N μ

theorem one_pair_of_templates (h : TemplateLayouts.{u}) : OnePairLayouts.{u} := by
  obtain ⟨μ, hpos, N, hl⟩ := h
  let β := min (μ / 3) (1 / 3)
  let γ := β / 200
  have hb : 0 < β := lt_min (by positivity) (by positivity)
  have he : 3 * β ≤ μ := by linarith only [show β ≤ μ / 3 from min_le_left _ _]
  have hs : 3 * β ≤ 1 := by linarith only [show β ≤ 1 / 3 from min_le_right _ _]
  have hp : 0 < γ := by unfold γ; positivity
  obtain ⟨D, hd⟩ := exists_nat_gt (308 / γ)
  refine ⟨γ ^ 2, by positivity, max (23 * N) D, ?_⟩
  intro V fV nV
  exact one_pair_of_template (hl V) hp (by unfold γ; linarith only [hs])
    (by unfold γ; linarith) hs he hd.le

theorem extension_of_templates (h : TemplateLayouts.{u}) : DenseExtension.{u} :=
  extension_of_one_pair (one_pair_of_templates h)

end LinearArboricity.Dense
