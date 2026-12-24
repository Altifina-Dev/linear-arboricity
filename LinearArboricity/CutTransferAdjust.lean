import LinearArboricity.CutTransferPair

/-!
# Changes of mass in a sequence of tests

Keep the linear tests controlling degrees separate from the cut tests.
Only the sum of the deterministic errors is needed in each column.
-/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U V X Y X' Y' : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y]
    [Fintype X'] [Fintype Y'] {W : U → V → ℝ} {L : Side U X} {R : Side V Y}
    {L' : Side U X'} {R' : Side V Y'} {γ ε δ r t ε₀ : ℝ} {m : ℕ}

def Adjustment (W : U → V → ℝ) (L : Side U X) (L' : Side U X') (r t : ℝ) (m : ℕ) (δ : ℝ) :=
  ∃ (n : ℕ) (ξ : Fin n → U → ℝ), (n : ℝ) ≤ r ∧ (∀ i u, |ξ i u| ≤ r) ∧
    (∀ i, Tests W r t m (ξ i)) ∧ ∀ v, ∑ u, |grouped L' univ u - grouped L univ u -
      ∑ i, ξ i u| * W u v ≤ δ

def DegreeControl (W : U → V → ℝ) (L : Side U X) (ε : ℝ) :=
  ∀ v, |∑ u, W u v * grouped L univ u - 1| ≤ ε

theorem Adjustment.bound (a : Adjustment W L L' r t m δ) (b : Bounds W r t)
    (hR : total R univ ≤ m * √t) : Change W L L' R (2/r^4 + 2*δ) := by
  obtain ⟨n, ξ, hn, hξ, h, ha⟩ := a
  exact b.change hR univ (by simpa using hn) ξ (fun i _ ↦ hξ i) (fun i _ ↦ h i)
    (fun u ↦ grouped L' univ u - grouped L univ u - ∑ i, ξ i u)
    (fun _ ↦ by ring) ha

omit [Fintype V] [Fintype Y] in
theorem DegreeControl.close (a : DegreeControl W L ε) (R : Side V Y) :
    Close (transpose W) R L ε := by
  intro y
  have he := abs_le.mp (a (R.row y))
  have hu := grouped_level (transpose W) L univ (R.row y)
  rw [← hu]
  unfold transpose
  exact ⟨by linarith only [he.1], by linarith only [he.2]⟩

omit [Fintype U] [Fintype V] [Fintype X] [Fintype X'] in
theorem Close.pull (a : Close W L R ε₀) (hL : Function.Surjective L.row)
    (L' : Side U X') (hε : ε₀ ≤ ε) : Close W L' R ε := by
  intro x
  obtain ⟨u, hu⟩ := hL (L'.row x)
  rw [← hu]
  obtain ⟨ha, hb⟩ := a u
  exact ⟨by linarith only [ha, hε], by linarith only [hb, hε]⟩

theorem reweight (b : Bounds W r t) (b' : Bounds (transpose W) r t)
    (hL : Function.Surjective L.row) (hR : Function.Surjective R.row)
    (hr : total R univ ≤ m * √t) (hl : total L' univ ≤ m * √t)
    (a : Balanced W L R ε₀) (he : ε₀ ≤ ε) (hε : 0 ≤ ε)
    (hδ : 0 ≤ δ) (hg : 0 < γ) (hg' : γ ≤ 1) (hs : 12*ε + (2/r^4 + 2*δ) ≤ γ / 16)
    (al : Adjustment W L L' r t m δ) (ar : Adjustment (transpose W) R R' r t m δ)
    (dl : DegreeControl W L' ε) (dr : DegreeControl (transpose W) R' ε)
    (exp : Expands W L R γ) : Balanced W L' R' ε ∧ Expands W L' R' (γ / 64) := by
  have hp := b.pos
  have h₀ : Balanced W L R ε := ⟨a.left.pull hL _ he, a.right.pull hR _ he⟩
  have h₁ : Balanced W L' R ε := ⟨a.left.pull hL _ he, dl.close _⟩
  have h₂ : Balanced W L' R' ε := ⟨dr.close _, dl.close _⟩
  exact ⟨h₂, two_sides b.nonneg hg hg' hε (by positivity) hs h₀ h₁ h₂
    (al.bound b hr) (ar.bound b' hl) exp⟩

omit [Fintype V] [Fintype Y] in
theorem range_of_grouped (L : Side U X) {M N : ℝ} (ht : 0 < t)
    (hc : (Fintype.card U : ℝ) ≤ N) (hm : 0 ≤ M) (h : ∀ u, grouped L univ u ≤ M) :
    total L univ ≤ (⌈M * N / √t⌉₊ : ℝ) * √t := by
  refine le_trans ?_ ((div_le_iff₀ (sqrt_pos.mpr ht)).mp (Nat.le_ceil _))
  rw [← grouped_sum]
  refine le_trans (sum_le_sum (fun u _ ↦ h u)) ?_
  rw [sum_const, nsmul_eq_mul, card_univ, mul_comm]
  exact mul_le_mul_of_nonneg_left hc hm

end LinearArboricity.Cut
