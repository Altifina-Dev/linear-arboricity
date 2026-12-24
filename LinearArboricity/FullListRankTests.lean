import LinearArboricity.FullListNear

/-! Simultaneous tests for the label degrees, the end degrees with
multiplicity, and the control sets. The dependency neighborhoods use
distinct ends, just as in CutTransferRankControl. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Nibble Sampling LocalLemma Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {V I : Type u} [Fintype V] [Fintype I] {n r : ℕ} {M : SimpleGraph V}
    {A T : Fin n → SimpleGraph V} {w : Link V n → ℝ} {C : I → Finset (Point V n)}
    {m : I → ℝ} {h μ : ℝ} {z : Draw V r}

lemma Weighted.rows (a : Weighted A w C m h μ) (t : Sparse A T C h μ) (s : Scale h μ r)
    (i : Test V I n r) : ((basis M T C i).card : ℝ) ≤ 10*budget μ m i ∧
      ((basis M T C i).card : ℝ) ≤ exp (10*h) := by
  have hb : ((basis M T C i).card : ℝ) ≤ (items T C i).card := Nat.cast_le.mpr card_image_le
  have he : exp h ≤ exp (10*h) := exp_le_exp.mpr (by linarith only [s.pos])
  cases i with
  | inl z =>
    have hh : ((items T C (.inl z)).card : ℝ) ≤ 4*μ := by
      cases z with
      | inl j =>
        change ((tips (T j)).card : ℝ) ≤ _
        have hh := (t.upper (.inl j)).trans s.doubled
        rw [label_degree] at hh
        have h₁ : ((tips (T j)).card : ℝ) ≤ 2 * (T j).edgeFinset.card := by
          exact_mod_cast tips_count (T j)
        linarith only [hh,h₁]
      | inr p =>
        change ((around T p.1).card : ℝ) ≤ _
        exact (Nat.cast_le.mpr (around_bound T p.1)).trans
          ((t.ends s p.1).trans (by linarith only [s.mpos]))
    have he' : 4 * exp h ≤ exp (10*h) := by
      have hh : 4 ≤ exp (9*h) := by linarith only [s.large,Real.add_one_le_exp (9*h)]
      refine le_trans (mul_le_mul_of_nonneg_right hh (exp_pos _).le) ?_
      rw [← exp_add,show 9*h + h = 10*h by ring]
    exact ⟨hb.trans (hh.trans (by change 4*μ ≤ 10*μ; linarith only [s.mpos])),
      hb.trans (hh.trans ((mul_le_mul_of_nonneg_left s.upper (by norm_num)).trans he'))⟩
  | inr i =>
    have hh := hb.trans (Nat.cast_le.mpr (ends_card (C i)))
    exact ⟨hh.trans (a.controls i),hh.trans ((a.size i).trans he)⟩

lemma Weighted.item_count (a : Weighted A w C m h μ) (t : Sparse A T C h μ) (s : Scale h μ r)
    (x : V) :
    ((univ.filter fun i : Test V I n r ↦ x ∈ items T C i).card : ℝ) ≤
      7 * exp h * exp h := by
  have he : (univ.filter fun i : Test V I n r ↦ x ∈ items T C i).card =
      (univ.filter fun j ↦ x ∈ tips (T j)).card + (around T x).card * (2*r) +
      (univ.filter fun i ↦ Sum.inr x ∈ C i).card := by
    simp only [card_eq_sum_ones,sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,items,
      Sum.elim_inl,Sum.elim_inr,area,endsOf,mem_filter,mem_univ,true_and]
    have hu (y : V) : x ∈ around T y ↔ y ∈ around T x := around_symm
    simp only [hu,sum_const,card_univ,Fintype.card_bool,Fintype.card_fin,
      smul_eq_mul,← mul_sum,← sum_filter]
    simp [mul_comm]
    ring
  rw [he,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  have hu := t.ends s x
  have ha := (Nat.cast_le.mpr (tips_column T x)).trans hu
  have hb := (Nat.cast_le.mpr (around_bound T x)).trans hu
  have hc : 1 ≤ exp h := Real.one_le_exp_iff.mpr s.pos.le
  have hl := mul_le_mul hb (mul_le_mul_of_nonneg_left s.rsmall (by norm_num : (0 : ℝ) ≤ 2))
    (by positivity) (mul_nonneg (by norm_num) s.mpos.le)
  linarith only [hl,ha,mul_le_mul_of_nonneg_right s.upper (exp_pos h).le,
    mul_le_mul_of_nonneg_left hc s.mpos.le,a.occurs (.inr x),mul_le_mul_of_nonneg_right hc (exp_pos h).le]

lemma Weighted.columns (a : Weighted A w C m h μ) (t : Sparse A T C h μ) (s : Scale h μ r)
    (k : Sym2 V) :
    ((univ.filter fun i : Test V I n r ↦ k ∈ basis M T C i).card : ℝ) ≤ exp (10*h) := by
  let X := univ.filter fun x ↦ key M x = k
  let B x := univ.filter fun i : Test V I n r ↦ x ∈ items T C i
  have hx : (X.card : ℝ) ≤ 2 := by exact_mod_cast key_card M k
  have hc : (univ.filter fun i : Test V I n r ↦ k ∈ basis M T C i) ⊆ X.biUnion B := by
    intro i hi
    obtain ⟨x,h,hk⟩ := mem_image.mp (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hk⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  calc
    _ ≤ ((∑ x ∈ X, (B x).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hc).trans card_biUnion_le)
    _ ≤ ∑ _x ∈ X, 7 * exp h * exp h := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun x _ ↦ a.item_count t s x
    _ ≤ 14 * exp h * exp h := by
      rw [sum_const,nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg (exp h))]
    _ ≤ _ := by
      have hh : 14 ≤ exp (8*h) := by linarith only [Real.add_one_le_exp (8*h),s.large]
      refine le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh (exp_pos _).le) (exp_pos _).le) ?_
      rw [← exp_add,← exp_add,show 8*h + h + h = 10*h by ring]


noncomputable def testValue (M : SimpleGraph V) (T : Fin n → SimpleGraph V)
    (C : I → Finset (Point V n)) : Test V I n r → Draw V r → ℝ :=
  Sum.elim (tally M T) (fun i ↦ extremes M (C i))

def Good (M : SimpleGraph V) (T : Fin n → SimpleGraph V) (h μ : ℝ) (z : Draw V r) : Prop :=
  ∀ i, |tally M T i z - mean (weight (fun _ : Sym2 V ↦ mass r)) (tally M T i)| ≤ μ / h^18

theorem Weighted.ranks (a : Weighted A w C m h μ) (t : Sparse A T C h μ) (s : Scale h μ r) :
    ∃ z : Draw V r, Good M T h μ z ∧ ∀ i, ((removed M (C i) z).card : ℝ) ≤ m i/h := by
  have hr : 0 < r := by exact_mod_cast s.rpos
  have hp := s.pos
  let v : State r := (⟨0,hr⟩,false)
  have hw (b : State r) : 0 ≤ mass r b := by unfold mass; positivity
  have hq := trivial_baseline (mass r) v hw (mass_sum hr)
  have ht : 0 ≤ 1 / h^20 ∧ 1 / h^20 * 4 ≤ 1 := by
    have hu : h ≤ h^20 := le_self_pow₀ s.one (by decide)
    rw [div_mul_eq_mul_div,div_le_one (by positivity)]
    exact ⟨by positivity,by linarith only [hu,s.large]⟩
  have he (i : Test V I n r) : μ ≤ budget μ m i := by
    cases i
    · exact le_rfl
    · exact a.scale _
  have hu (i : Test V I n r) : h^2 + (1/h^20)^2 *
      ((∑ _j ∈ basis M T C i, (1:ℝ)) * 4^2) ≤ 1/h^20 * (budget μ m i/h^18) := by
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact s.estimate (he i) (a.rows (M := M) t s i).1
  have hread (i : Test V I n r) : Reads (testValue M T C i) (basis M T C i) := by
    cases i
    · exact tally_reads M T _
    · exact extreme_reads M _
  have hchange (i : Test V I n r) : Changes (testValue M T C i) (basis M T C i) (fun _ ↦ 4) := by
    cases i
    · exact a.tally_changes t.subset M _
    · exact extreme_changes M _
  obtain ⟨z,hz⟩ := concentrate (p := fun _ ↦ mass r) (a := fun _ ↦ v) (q := fun _ ↦ 1)
    (fun _ ↦ hw) (fun _ ↦ mass_sum hr) (fun _ ↦ hq) s.room
    (testValue M T C) (basis M T C) (fun _ ↦ 4) (fun _ ↦ 1 / h^20)
    (fun i ↦ budget μ m i/h^18) hread hchange (fun i ↦ (a.rows (M := M) t s i).2) (a.columns (M := M) t s)
    (fun _ ↦ ht) hu
  refine ⟨z,fun i ↦ hz (.inl i),fun i ↦ ?_⟩
  rw [removed_card]
  have hc : extremes M (C i) z - mean (weight (fun _ : Sym2 V ↦ mass r))
      (extremes M (C i)) ≤ m i/h^18 := (abs_le.mp (hz (.inr i))).2
  rw [extreme_mean _ _ hr] at hc
  have hm := s.mpos.trans_le (a.scale i)
  have hl := (Nat.cast_le (α := ℝ)).mpr (ends_card (C i)) |>.trans (a.controls i)
  have he' : (21:ℝ)*h ≤ h^11 := by
    have hh := pow_le_pow_right₀ s.one (by decide : 2 ≤ 11)
    linarith only [hh,mul_le_mul_of_nonneg_right s.large hp.le,hp]
  have hu' : m i / h^18 ≤ m i / (21*h) := div_le_div_of_nonneg_left hm.le (by positivity)
    (he'.trans (pow_le_pow_right₀ s.one (by decide)))
  have ht' : 1/(r:ℝ) ≤ 1/(21*h) := one_div_le_one_div_of_le (by positivity) (he'.trans s.ranks)
  have hb := mul_le_mul hl ht' (by positivity) (by positivity)
  have hk : 10*m i*(1/(21*h)) + m i/(21*h) ≤ m i/h := by field_simp; linarith only [hm]
  linarith only [hc,hb,hu',hk]

end LinearArboricity.Cycles.StageRanks
