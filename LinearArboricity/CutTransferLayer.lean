import LinearArboricity.CutTestUniform
import LinearArboricity.CutTransferAdjust
import LinearArboricity.CutTransferHall

/-! The weighted sets used to form directed layers in §11. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U V Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    {W : U → V → ℝ} {γ ε r t α : ℝ} {R : Side V Y}

def unitSide (U : Type*) : Side U U := ⟨id, fun _ ↦ 1, fun _ ↦ zero_lt_one⟩

noncomputable def layer (S : Finset U) (ha : 0 < α) : Side U S :=
  ⟨Subtype.val, fun _ ↦ 1/α, fun _ ↦ one_div_pos.mpr ha⟩

omit [Fintype U] in
theorem layer_grouped (S : Finset U) (ha : 0 < α) (u : U) :
    grouped (layer S ha) univ u = if u ∈ S then 1/α else 0 := by
  rw [grouped, sum_filter]
  by_cases hu : u ∈ S
  · rw [sum_eq_single (⟨u, hu⟩ : S), if_pos hu]
    · simp [layer]
    · intro v _ hv
      have hh : v.val ≠ u := fun h ↦ hv (Subtype.ext h)
      simp [layer, hh]
    · exact fun h ↦ False.elim (h (mem_univ _))
  · rw [if_neg hu]
    refine sum_eq_zero fun v _ ↦ ?_
    have hh : v.val ≠ u := fun h ↦ hu (h ▸ v.property)
    simp [layer, hh]

theorem layer_gain (S : Finset U) (ha : 0 < α) (u : U) :
    grouped (layer S ha) univ u - grouped (unitSide U) univ u = gain α (bits S u) := by
  have he : grouped (unitSide U) univ u = 1 := by
    rw [grouped, sum_filter]
    simp [unitSide]
  rw [he, layer_grouped]
  simp [gain, bits]

omit [Fintype U] in
theorem layer_total (S : Finset U) (ha : 0 < α) :
    total (layer S ha) univ = S.card * (1/α) := by
  rw [constant_total (μ := 1/α) (fun _ ↦ rfl), card_univ, Fintype.card_coe]

omit [Fintype V] in
theorem layer_control (S : Finset U) (ha : 0 < α)
    (hd : ∀ v, α * (1 - ε) ≤ ∑ u ∈ S, W u v ∧ ∑ u ∈ S, W u v ≤ α * (1 + ε)) :
    DegreeControl W (layer S ha) ε := by
  intro v
  have he : ∑ u, W u v * grouped (layer S ha) univ u = (∑ u ∈ S, W u v)/α := by
    simp only [layer_grouped, mul_ite, mul_zero, ← sum_filter,
      show univ.filter (fun u ↦ u ∈ S) = S by ext; simp]
    rw [← sum_mul, mul_one_div]
  obtain ⟨hl, hr⟩ := hd v
  rw [he, abs_le]
  exact ⟨by rw [le_sub_iff_add_le, le_div_iff₀ ha]; linarith only [hl],
    by rw [sub_le_iff_le_add, div_le_iff₀ ha]; linarith only [hr]⟩

theorem layer_change (b : Bounds W r t) (ha : 0 < α) (hl : 1/α ≤ r)
    {m : ℕ} (hm : total R univ ≤ m * √t) (S : Finset U)
    (hs : Tests W r t m (fun u ↦ gain α (bits S u))) :
    Change W (unitSide U) (layer S ha) R (2/r^5) := by
  apply b.single hm
  · intro u
    rw [layer_gain]
    have hr := b.one
    have hh := one_div_pos.mpr ha
    unfold gain
    split <;> rw [abs_le] <;> constructor <;> linarith
  · simpa only [layer_gain] using hs

noncomputable def layerRange (U : Type*) [Fintype U] (t : ℝ) :=
  ⌈2 * Fintype.card U / √t⌉₊

theorem layers {W : U → U → ℝ} (b : Bounds W r t) (b' : Bounds (transpose W) r t)
    (a : Balanced W (unitSide U) (unitSide U) ε) (e : Expands W (unitSide U) (unitSide U) γ)
    (hg : 0 < γ) (hg' : γ ≤ 1) (he : 0 ≤ ε) (hs : 12*ε + 2/r^5 ≤ γ / 16)
    (ha : 0 < α) (hl : 1/α ≤ r)
    (T S : Finset U) (ht : (T.card : ℝ) = α * Fintype.card U)
    (dt : DegreeControl W (layer T ha) ε) (ds : DegreeControl (transpose W) (layer S ha) ε)
    (ct : Tests W r t (layerRange U t) (fun u ↦ gain α (bits T u)))
    (cs : Tests (transpose W) r t (layerRange U t) (fun u ↦ gain α (bits S u))) :
    Balanced W (layer T ha) (layer S ha) ε ∧ Expands W (layer T ha) (layer S ha) (γ / 64) := by
  have hr := b.pos
  have hh : (Fintype.card U : ℝ) ≤ layerRange U t * √t := by
    refine le_trans ?_ ((div_le_iff₀ (sqrt_pos.mpr b.time)).mp (Nat.le_ceil _))
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)
  have ht' : total (layer T ha) univ ≤ layerRange U t * √t := by
    rw [layer_total, ht, mul_one_div, mul_comm α, mul_div_cancel_right₀ _ ha.ne']
    exact hh
  have hu : total (unitSide U) univ ≤ layerRange U t * √t := by
    rw [constant_total (μ := 1) (fun _ ↦ rfl), card_univ, mul_one]
    exact hh
  have h₁ : Balanced W (layer T ha) (unitSide U) ε :=
    ⟨fun x ↦ a.left x.val, dt.close _⟩
  have h₂ : Balanced W (layer T ha) (layer S ha) ε := ⟨ds.close _, dt.close _⟩
  exact ⟨h₂, two_sides b.nonneg hg hg' he (by positivity) hs a h₁ h₂
    (layer_change b ha hl hu T ct) (layer_change b' ha hl ht' S cs) e⟩

end LinearArboricity.Cut
