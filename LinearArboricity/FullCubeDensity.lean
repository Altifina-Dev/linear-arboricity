import LinearArboricity.FullCubeCopies

/-! The contribution of the original copies and that of the joining
edges in equation (regular) of §7. -/

open Finset SimpleGraph Real LinearArboricity.Body
open scoped Classical

namespace LinearArboricity.Cube

universe u v

variable {V W : Type u} {I : Type v} {G : SimpleGraph V} {H F : SimpleGraph W}
    {p : W → V} {w : W → I → Bool} {d : ℕ} {θ ρ : ℝ} {Y : Finset W}

lemma log_bound (hd : 128 ≤ ρ^2 * d) (hr : 0 < ρ) :
    2 * (log (2 * d) / log 2) ≤ ρ / 2 * d := by
  have hp : (0:ℝ) < d := pos_of_mul_pos_right (by linarith only [hd] : 0 < ρ^2*d)
    (sq_nonneg _)
  have he : 1/2 ≤ log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at this
    linarith
  have ht := Real.sqrt_pos_of_pos (show (0:ℝ) < 2*d by positivity)
  have hl := Real.log_le_sub_one_of_pos (half_pos ht)
  rw [Real.log_div ht.ne' (by norm_num),Real.log_sqrt (by positivity)] at hl
  have hu : log (2*d) ≤ √(2*d) := by
    linarith only [hl,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hs : √(2*d) ≤ ρ * d / 8 := by
    rw [Real.sqrt_le_left (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hd hp.le]
  rw [← mul_div_assoc,div_le_iff₀ (Real.log_pos (by norm_num))]
  linarith only [hu,hs,mul_le_mul_of_nonneg_left he (mul_pos hr hp).le]

variable [Fintype W]

lemma Splits.added (h : Splits H) (hy : (Y.card:ℝ) ≤ 2*d) :
    ∑ y ∈ Y, (degIn H Y y : ℝ) ≤ 2 * (Y.card:ℝ) * (log (2*d) / log 2) := by
  rcases Y.eq_empty_or_nonempty with h0 | hn
  · simp [h0]
  have hp : (0:ℝ) < Y.card := Nat.cast_pos.mpr (card_pos.mpr hn)
  have hl := (log_le (card_pos.mpr hn)).trans
    (div_le_div_of_nonneg_right (Real.log_le_log hp hy) (Real.log_pos (by norm_num)).le)
  have ht : (inc H Y : ℝ) ≤ ((2 * (Y.card * Nat.log 2 Y.card) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (h.incidences Y)
  rw [inc,between,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,← mul_assoc] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left hl (by positivity))

lemma Copies.degrees (h : Copies G H F p w) (Y : Finset W) (x : W) :
    degIn H Y x = degIn F Y x + degIn (H \ F) Y x := by
  simp only [degIn_as_sum,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases hf : F.Adj y x
  · simp [hf,h.sub hf]
  · simp [hf]

variable [Fintype V] [Fintype I]

lemma Copies.inside (h : Copies G H F p w)
    (hs : ∀ X : Finset V, (X.card : ℝ) ≤ (1+θ)*d → Cluster.Sparse G d ρ X)
    (hy : (Y.card:ℝ) ≤ (1+θ)*d) : Cluster.Sparse F d ρ Y := by
  rw [Cluster.sparse_iff,show (1-ρ)*d*Y.card = ∑ _y ∈ Y, (1-ρ)*d by simp [mul_comm],
    ← sum_fiberwise Y w (fun x => (degIn F Y x : ℝ)),← sum_fiberwise Y w (fun _ => (1-ρ)*d)]
  refine sum_le_sum fun b _ => ?_
  let X := Y.filter fun x => w x = b
  let A := X.image p
  have hi : Set.InjOn p X := fun x hx y hy he =>
    h.joint x y he ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hc : A.card = X.card := card_image_of_injOn hi
  have ha := (Cluster.sparse_iff G d ρ A).mp (hs A
    ((Nat.cast_le.mpr (hc.le.trans (card_le_card (filter_subset _ _)))).trans hy))
  rw [hc,show A = X.image p from rfl,sum_image hi] at ha
  change ∑ y ∈ X, (degIn F Y y : ℝ) ≤ ∑ _y ∈ X, (1-ρ)*d
  rw [sum_const,nsmul_eq_mul,mul_comm (X.card:ℝ)]
  refine le_trans (sum_le_sum fun x hx => Nat.cast_le.mpr ?_) ha
  refine card_le_card_of_injOn p ?_ ?_
  · intro y hy
    obtain ⟨he,hy⟩ := mem_inter.mp hy
    obtain ⟨hw,ha⟩ := (h.original x y).mp ((mem_neighborFinset F x y).mp he)
    exact mem_inter.mpr ⟨(mem_neighborFinset G _ _).mpr ha,mem_image_of_mem _
      (mem_filter.mpr ⟨hy,hw.symm.trans (mem_filter.mp hx).2⟩)⟩
  · apply hi.mono
    intro y hy
    obtain ⟨he,hy⟩ := mem_inter.mp hy
    have hw := ((h.original x y).mp ((mem_neighborFinset F x y).mp he)).1
    exact mem_filter.mpr ⟨hy,hw.symm.trans (mem_filter.mp hx).2⟩

theorem Copies.sparse (h : Copies G H F p w)
    (hd : 128 ≤ ρ^2 * d) (hr : 0 < ρ) (ht : θ ≤ 1)
    (hs : ∀ X : Finset V, (X.card : ℝ) ≤ (1+θ)*d → Cluster.Sparse G d ρ X)
    (hy : (Y.card:ℝ) ≤ (1+θ)*d) : Cluster.Sparse H d (ρ/2) Y := by
  have hY : (Y.card:ℝ) ≤ 2*d :=
    hy.trans (mul_le_mul_of_nonneg_right (by linarith only [ht]) (Nat.cast_nonneg _))
  have ho := (Cluster.sparse_iff F d ρ Y).mp (h.inside hs hy)
  rw [Cluster.sparse_iff]
  simp_rw [h.degrees,Nat.cast_add,sum_add_distrib]
  linarith only [ho,h.cube.added hY,mul_le_mul_of_nonneg_right (log_bound hd hr)
    (Nat.cast_nonneg (α := ℝ) Y.card)]

end LinearArboricity.Cube
