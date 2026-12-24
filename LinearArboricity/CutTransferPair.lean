import LinearArboricity.CutTest

/-!
# Changing both sides and summing the errors

The intermediate copy has the new left vertices and the original right
vertices. Tests in each direction control only the corresponding change.
-/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cut

variable {U V X Y X' Y' I : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y]
    [Fintype X'] [Fintype Y'] {W : U → V → ℝ} {L : Side U X} {R : Side V Y}
    {L' : Side U X'} {R' : Side V Y'} {γ ε δ r t : ℝ} {m : ℕ}

def Change (W : U → V → ℝ) (L : Side U X) (L' : Side U X') (R : Side V Y) (δ : ℝ) :=
  ∀ S, |response W R (fun u ↦ grouped L' univ u - grouped L univ u) S| ≤ δ * total R S

theorem two_sides (hw : ∀ u v, 0 ≤ W u v) (hg : 0 < γ) (hg' : γ ≤ 1)
    (he : 0 ≤ ε) (hd : 0 ≤ δ) (hsmall : 12*ε + δ ≤ γ / 16)
    (a : Balanced W L R ε) (b : Balanced W L' R ε) (c : Balanced W L' R' ε)
    (hl : Change W L L' R δ) (hr : Change (transpose W) R R' L' δ)
    (hexp : Expands W L R γ) : Expands W L' R' (γ / 64) := by
  have h₁ := changing_rows hw hg hg' he hd (by linarith) a b hl hexp
  have h₂ := changing_rows (W := transpose W) (fun u v ↦ hw v u)
    (by positivity : 0 < γ / 8) (by linarith) he hd (by linarith) b.swap c.swap hr h₁.swap
  rw [show γ / 64 = γ / 8 / 8 by ring]
  exact h₂.swap

omit [Fintype U] in
theorem total_subset (L : Side U X) (S : Finset X) : total L S ≤ total L univ :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ ↦ (L.pos x).le

theorem Bounds.change (b : Bounds W r t) (hR : total R univ ≤ m * √t) (A : Finset I)
    (ha : (A.card : ℝ) ≤ r) (ξ : I → U → ℝ) (hξ : ∀ i ∈ A, ∀ u, |ξ i u| ≤ r)
    (tests : ∀ i ∈ A, Tests W r t m (ξ i)) (η : U → ℝ)
    (split : ∀ u, grouped L' univ u - grouped L univ u = (∑ i ∈ A, ξ i u) + η u)
    (small : ∀ v, ∑ u, |η u| * W u v ≤ δ) :
    Change W L L' R (2/r^4 + 2*δ) := by
  intro S
  have hl := b.response_sum A ha ξ hξ tests R S ((total_subset R S).trans hR)
  have hr := deterministic b.nonneg R η small S
  have he : Cut.response W R (fun u ↦ grouped L' univ u - grouped L univ u) S =
      Cut.response W R (fun u ↦ ∑ i ∈ A, ξ i u) S + Cut.response W R η S := by
    simp only [Cut.response, split, add_mul, sum_add_distrib]
  rw [he, add_mul]
  exact (abs_add_le _ _).trans (add_le_add hl hr)

theorem Bounds.single (b : Bounds W r t) (hR : total R univ ≤ m * √t)
    (hξ : ∀ u, |grouped L' univ u - grouped L univ u| ≤ r)
    (tests : Tests W r t m (fun u ↦ grouped L' univ u - grouped L univ u)) :
    Change W L L' R (2/r^5) :=
  fun S ↦ b.response hξ tests R S ((total_subset R S).trans hR)

end LinearArboricity.Cut
