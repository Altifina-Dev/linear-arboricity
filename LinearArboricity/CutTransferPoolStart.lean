import LinearArboricity.CutTransferPool

/-! The two test matrices and the initial weighted graph, directly from §8.4. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cut

open Body Scale

variable {V I : Type*} [Fintype V] {J : SimpleGraph V} {X Y A : Finset V}
    {d : ℕ} {P : Finset (SimpleGraph V)} {Q : I → SimpleGraph V → SimpleGraph V}
    {t : I → ℝ} {last : I}

set_option maxRecDepth 8192 in
theorem pool_parameters (g : Growth 3000 d) (hd : Ready d) :
    2 ≤ L3 d ^ 9 ∧ (L3 d ^ 9)^100 ≤ L4 d ∧ (n0 d : ℝ) ≤ exp (L3 d ^ 9) ∧
    (L2 d ^ 12)^2 ≤ L3 d ^ 9 ∧ 2 * L2 d ^ 12 ≤ L3 d ^ 9 ∧ L2 d ^ 12 ≤ L4 d := by
  have h₃ : 2 ≤ L3 d := (g.one 3).trans (Nat.le_ceil _)
  have h₁ : 1 ≤ L3 d := by linarith
  have h₂ : L2 d ^ 3000 ≤ L3 d ^ 9 :=
    g.two_le.trans (le_self_pow₀ h₁ (by decide : 9 ≠ 0))
  have hs : ∀ k : ℕ, k ≤ 3000 → L2 d ^ k ≤ L3 d ^ 9 := fun k hk ↦
    (pow_le_pow_right₀ hd.one hk).trans h₂
  refine ⟨h₃.trans (le_self_pow₀ h₁ (by decide : 9 ≠ 0)), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← pow_mul]
    exact (pow_le_pow_right₀ h₁ (by decide : 9*100 ≤ 3000)).trans g.three_le
  · have hp : (0:ℝ) < n0 d := (exp_pos _).trans_le (Nat.le_ceil _)
    exact (log_le_iff_le_exp hp).mp (hd.size.trans (hs _ (by decide)))
  · rw [← pow_mul]
    exact hs _ (by decide)
  · refine le_trans (mul_le_mul_of_nonneg_right (by linarith only [hd.scale] : 2 ≤ L2 d)
      (pow_nonneg hd.pos.le _)) ?_
    rw [← pow_succ']
    exact hs _ (by decide)
  · exact (hs 12 (by decide)).trans ((pow_le_pow_right₀ h₁ (by decide : 9 ≤ 3000)).trans g.three_le)

structure PoolStart (J Q : SimpleGraph V) (X Y : Finset V) (d : ℕ) (t : ℝ) : Prop where
  left : ∀ v ∈ X, 0 < share d J v
  right : ∀ v ∈ Y, 0 < share d J v
  bounds : Bounds (array Q X Y (share d J) t) (L3 d ^ 9) t
  dual : Bounds (transpose (array Q X Y (share d J) t)) (L3 d ^ 9) t
  close : Balanced (array Q X Y (share d J) t)
    (panel X (share d J) left) (panel Y (share d J) right) (L2 d ^ 12 * (1/L4 d))
  ratio : Expands (array Q X Y (share d J) t)
    (panel X (share d J) left) (panel Y (share d J) right) (1/L2 d ^ 2100 / 2)

theorem pool_start (f : Pool.Pools P d A t last Q) (g : Growth 3000 d) (hd : Ready d)
    (i : I) (ht : L4 d ≤ t i) (e : Expander J d) (hj : J ∈ P)
    (h : Disjoint X Y) (hu : X ∪ Y = verts J) (hs : Sides J X) :
    PoolStart J (Q i J) X Y d (t i) := by
  obtain ⟨hr, htime, hsize, hm, hm', hfour⟩ := pool_parameters g hd
  have hM := pow_pos hd.pos 12
  have hp := hM.trans_le hfour
  have ht' := hp.trans_le ht
  have he := htime.trans ht
  have hε := (one_div_pos.mpr hp).le
  have hε' : L2 d ^ 12 * (1 / L4 d) ≤ 1 := by rw [← mul_div_assoc, mul_one, div_le_one hp]; exact hfour
  have hX : X ⊆ verts J := hu ▸ subset_union_left
  have hY : Y ⊆ verts J := hu ▸ subset_union_right
  have hl (u) (h : u ∈ X) := e.share_le hd (hX h)
  have hr' (v) (h : v ∈ Y) := e.share_le hd (hY h)
  have hx (u) (hu : u ∈ X) := (one_div_pos.mpr hM).trans_le (hl _ hu)
  have hy (v) (hv : v ∈ Y) := (one_div_pos.mpr hM).trans_le (hr' _ hv)
  have hx' (u) (hu' : u ∈ X) (v) (hv : (Q i J).Adj u v) : v ∈ Y := by
    have ha := f.sub i J hj hv
    have hmem : v ∈ verts J := mem_verts.mpr ⟨_, ha.symm⟩
    rw [← hu] at hmem
    exact (mem_union.mp hmem).resolve_left ((hs _ _ ha).mp hu')
  have hy' (v) (hv : v ∈ Y) (u) (hu' : (Q i J).Adj v u) : u ∈ X :=
    (hs _ _ (f.sub i J hj hu'.symm)).mpr (disjoint_right.mp h hv)
  have hL := array_close hx hy ht' hx' (fun u hu ↦ f.degree i J hj u (hX hu)) hM hε hl
  have hR := array_close hy hx ht' hy' (fun v hv ↦ f.degree i J hj v (hY hv)) hM hε hr'
  have hc : ((verts J).card : ℝ) ≤ exp (L3 d ^ 9) := (Nat.cast_le.mpr e.size).trans hsize
  refine ⟨hx, hy, ?_, ?_, ⟨hL, by rw [array_swap]; exact hR⟩, ?_⟩
  · exact array_bounds hx hy hM hl hr' (by rw [array_swap]; exact hR) hε' hr he
      ((Nat.cast_le.mpr (card_le_card hY)).trans hc) hm hm'
  · rw [array_swap]
    exact array_bounds hy hx hM hr' hl (by rw [array_swap]; exact hL) hε' hr he
      ((Nat.cast_le.mpr (card_le_card hX)).trans hc) hm hm'
  · refine array_ratio hx hy ht' (f.sub i J hj) hs h hu fun U B hud hub ↦ ?_
    convert f.ratio i J hj U B hud hub using 1
    ring

end LinearArboricity.Cut
