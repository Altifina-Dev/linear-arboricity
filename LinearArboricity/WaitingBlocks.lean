import LinearArboricity.WaitingScoreBudget

/-! Partition the hubs of each expander into blocks of groups. A
bound on one block controls every one of its hubs. Summing over
blocks also gives the required bound on the total number of cuts. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Transfer Sequence Directions Trace Links Signs Free.Slots

universe u

variable {W U J : Type u} [Fintype W] [Fintype U]
    {P : U → J} {group : U → W} {d K k m : ℕ}

abbrev Blocks (W : Type u) [Fintype W] (m : ℕ) := Fin (Fintype.card W / m + 1)

noncomputable def block (m : ℕ) (i : W) : Blocks W m :=
  ⟨(Fintype.equivFin W i).val / m,Nat.lt_succ_of_le
    (Nat.div_le_div_right (Fintype.equivFin W i).isLt.le)⟩

noncomputable def divide (P : U → J) (group : U → W) (m : ℕ) (v : U) :=
  (P v,block m (group v))

lemma divide_count (hi : ∀ j, Set.InjOn group ↑(univ.filter fun v => P v = j))
    (hm : 0 < m) (b : J × Blocks W m) :
    (univ.filter fun v => divide P group m v = b).card ≤ m := by
  let f := fun v => (Fintype.equivFin W (group v)).val % m
  refine le_trans ?_ (card_range m).le
  refine card_le_card_of_injOn f (fun _ _ => mem_range.mpr (Nat.mod_lt _ hm)) ?_
  intro v hv u hu he
  have hh := (mem_filter.mp hv).2.trans (mem_filter.mp hu).2.symm
  obtain ⟨hp,hq⟩ := Prod.mk.inj hh
  have hz : (Fintype.equivFin W (group v)).val / m =
      (Fintype.equivFin W (group u)).val / m := congrArg Fin.val hq
  apply hi (P u) (mem_filter.mpr ⟨mem_univ _,hp⟩) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  apply (Fintype.equivFin W).injective
  apply Fin.ext
  exact (Nat.mod_add_div _ m).symm.trans ((congrArg₂ Nat.add he
    (congrArg (m * ·) hz)).trans (Nat.mod_add_div _ m))

lemma divide_sum {R : Type*} [AddCommMonoid R] (P : U → J) (group : U → W) (m : ℕ)
    (j : J) (f : U → R) :
    (∑ b, ∑ v ∈ univ.filter (fun v => divide P group m v = (j,b)), f v) =
      ∑ v ∈ univ.filter (fun v => P v = j), f v := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : P v = j <;> simp [divide,hv]

noncomputable def blockCost (m d : ℕ) (w : ℝ) :=
  Links.fee m (d^3) (blockSize d 50) w (hubThreshold d)

noncomputable def sumCost (W : Type u) [Fintype W] (m d : ℕ) (w : ℝ) :=
  Fintype.card (Blocks W m) * blockCost m d w

lemma block_small {w : ℝ} (hd : Transfer.Large K d) (hw : 0 ≤ w) :
    (blockCost (blockSize d 47) d w : ℝ) ≤ w/d + 2 := by
  have hm := blockSize_degree hd (by decide : 47 ≤ 1000)
  have he : (blockSize d 47:ℝ) * w / ((d^3:ℕ):ℝ) ≤ w/d := by
    have hu : 0 < (d:ℝ) := zero_lt_one.trans_le hd.one
    rw [Nat.cast_pow,div_le_div_iff₀ (by positivity) hu]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hw) hu.le) ?_
    have hf := pow_le_pow_right₀ hd.one (by decide : 2 ≤ 3)
    linarith only [mul_le_mul_of_nonneg_left hf hw]
  have hx : (blockSize d 47:ℝ) * hubThreshold d / blockSize d 50 ≤ 1 := by
    have hb := (length_estimates hd (by decide : 1 ≤ 50)).2.2
    have hb' : 0 < blockSize d 50 := by omega
    rw [div_le_iff₀ (by positivity),one_mul]
    have hl := blockSize_high hd 47
    have hu : hubThreshold d ≤ Scale.L2 d := by
      have hh := Real.rpow_le_rpow_of_exponent_le hd.growth.log_degree.le (by norm_num : (1:ℝ)/4 ≤ ↑(3:ℕ))
      rw [Real.rpow_natCast] at hh
      exact hh.trans (by linarith only [log_cube hd,pow_nonneg hd.pos.le 3])
    have hn : 0 ≤ Scale.L2 d := by linarith only [big hd]
    refine (mul_le_mul hl hu (by have := hd.pos; unfold hubThreshold; positivity) (by positivity)).trans ?_
    rw [mul_assoc,← pow_succ]
    exact (by linarith only [scale_gap hd (by decide : 48 < 50),
      pow_nonneg hn 48] : 2*Scale.L2 d^48 ≤ Scale.L2 d^50).trans (Nat.le_ceil _)
  have hh : ⌈(blockSize d 47:ℝ) * hubThreshold d / blockSize d 50⌉₊ ≤ 1 :=
    Nat.ceil_le.mpr (by simpa only [Nat.cast_one] using hx)
  have hl := Nat.ceil_lt_add_one
    (show 0 ≤ (blockSize d 47:ℝ) * w / ((d^3:ℕ):ℝ) by positivity)
  rw [blockCost,Links.fee,Nat.cast_add]
  linarith only [hl,he,show (↑⌈(blockSize d 47:ℝ)*hubThreshold d/blockSize d 50⌉₊:ℝ) ≤ 1 by
    exact_mod_cast hh]

end LinearArboricity.Terminal.Project
