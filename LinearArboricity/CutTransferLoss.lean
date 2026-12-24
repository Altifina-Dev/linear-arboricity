import LinearArboricity.CutTransferPair

/-! Stability of the weighted expansion and degrees under deletion of edges. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U V X Y : Type*} [Fintype X] [Fintype Y] {L : Side U X} {R : Side V Y}
    {W D : U → V → ℝ} {μ γ ε : ℝ}

def Loss (W D : U → V → ℝ) (L : Side U X) (R : Side V Y) (μ : ℝ) :=
  ∀ x, level W R univ (L.row x) - level D R univ (L.row x) ≤ μ

omit [Fintype X] [Fintype Y] in
theorem level_mono (h : ∀ u v, D u v ≤ W u v) (R : Side V Y) (S : Finset Y) (u : U) :
    level D R S u ≤ level W R S u :=
  sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (h _ _) (R.pos y).le

omit [Fintype X] in
theorem Loss.close (hl : Loss W D L R μ) (h : ∀ u v, D u v ≤ W u v) (hp : 0 ≤ μ)
    (a : Close W L R ε) : Close D L R (ε + μ) := by
  intro x
  obtain ⟨ha, hb⟩ := a x
  exact ⟨by linarith only [ha, hl x], by linarith only [hb, level_mono h R univ (L.row x), hp]⟩

omit [Fintype X] in
theorem Loss.rect (hl : Loss W D L R μ) (h : ∀ u v, D u v ≤ W u v)
    (T : Finset X) (S : Finset Y) : rect W L R T S - rect D L R T S ≤ μ * total L T := by
  rw [Cut.rect, Cut.rect, ← sum_sub_distrib, total, mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [← mul_sub, mul_comm μ]
  refine mul_le_mul_of_nonneg_left ?_ (L.pos x).le
  have he := hl x
  rw [← level_add_compl W R S, ← level_add_compl D R S] at he
  linarith only [he, level_mono h R Sᶜ (L.row x)]

theorem Expands.remove (a : Expands W L R γ) (h : ∀ u v, D u v ≤ W u v)
    (hl : Loss W D L R μ) (hr : Loss (transpose W) (transpose D) R L μ) :
    Expands D L R (γ - μ) := by
  have he (T : Finset X) (S : Finset Y) :
      crossing W L R T S - crossing D L R T S ≤ μ * (total L T + total R S) := by
    have hu := hr.rect (fun u v ↦ h v u) S Tᶜ
    rw [← rect_swap, ← rect_swap] at hu
    unfold crossing
    linarith only [hu, hl.rect h T Sᶜ]
  intro T S
  have ha := a T S
  have hb : crossing W L R T S - crossing D L R T S ≤
      μ * min (total L T + total R S) (total L Tᶜ + total R Sᶜ) := by
    rcases le_total (total L T + total R S) (total L Tᶜ + total R Sᶜ) with hc | hc
    · rw [min_eq_left hc]
      exact he T S
    · rw [min_eq_right hc]
      simpa only [crossing_compl] using he Tᶜ Sᶜ
  linarith only [ha, hb]

omit [Fintype X] in
theorem loss_sparse [Fintype V] (L : Side U X)
    (hW : ∀ u v, W u v ≤ γ) (hD : ∀ u v, 0 ≤ D u v)
    (hp : 0 ≤ γ) (he : 0 ≤ ε) (hm : ∀ v, grouped R univ v ≤ ε)
    (hs : ∀ u, (univ.filter fun v ↦ D u v ≠ W u v).card ≤ 1) :
    Loss W D L R (γ * ε) := by
  intro x
  let u := L.row x
  let S := univ.filter fun v ↦ D u v ≠ W u v
  rw [← grouped_level, ← grouped_level, ← sum_sub_distrib]
  calc
    _ = ∑ v ∈ S, (W u v - D u v) * grouped R univ v := by
      simp only [sub_mul]
      symm
      refine sum_subset (filter_subset _ _) fun v _ hv ↦ ?_
      simp [S] at hv
      simp [hv, u]
    _ ≤ ∑ _v ∈ S, γ * ε := by
      exact sum_le_sum fun v _ ↦ mul_le_mul
        (by linarith only [hW u v, hD u v]) (hm v) (grouped_nonneg R _ _) hp
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_of_le_one_left (mul_nonneg hp he) (by exact_mod_cast hs u)

end LinearArboricity.Cut
