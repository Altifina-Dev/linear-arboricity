import LinearArboricity.CutTransferRankScale

/-!
For each control we count its path ends at the two unusable extreme
states. The count depends on at most one random input per end. A path
changes it by at most two.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Nibble Sampling LocalLemma Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {V I : Type u} [Fintype V] [Fintype I] {n r : ℕ} {M : SimpleGraph V}
    {A T : Fin n → SimpleGraph V} {w : Link V n → ℝ} {C : I → Finset (Point V n)}
    {m : I → ℝ} {h μ : ℝ}

def Extreme (s : State r) := ¬ ∃ t, Next s t

lemma extreme_card (hr : 0 < r) : (univ.filter (Extreme (r := r))).card = 2 := by
  let a : State r := (⟨0,hr⟩,false)
  let b : State r := (⟨r-1,by omega⟩,true)
  have he : univ.filter (Extreme (r := r)) = {a,b} := by
    ext s
    rw [mem_filter,mem_insert,mem_singleton]
    constructor
    · obtain ⟨i,z⟩ := s
      intro hx
      cases z
      · by_cases hi : i.val = 0
        · exact Or.inl (Prod.ext (Fin.ext hi) rfl)
        exact (hx.2 ⟨(⟨i.val-1,by omega⟩,true),by unfold Next ht; simp; omega⟩).elim
      · by_cases hi : i.val = r-1
        · exact Or.inr (Prod.ext (Fin.ext hi) rfl)
        exact (hx.2 ⟨(⟨i.val+1,by omega⟩,false),by unfold Next ht; simp; omega⟩).elim
    · rintro (rfl | rfl) <;> refine ⟨mem_univ _,?_⟩ <;> rintro ⟨⟨i,z⟩,hg⟩ <;>
        cases z <;> simp [Next,ht,a,b] at hg <;> omega
  rw [he]
  have hn : a ≠ b := fun he ↦ Bool.false_ne_true (congrArg Prod.snd he)
  simp [hn]

noncomputable def endsOf (S : Finset (Point V n)) :=
  univ.filter fun v ↦ Sum.inr v ∈ S

noncomputable def region (M : SimpleGraph V) (S : Finset (Point V n)) :=
  (endsOf S).image (key M)

noncomputable def extremes (M : SimpleGraph V) (S : Finset (Point V n)) (z : Draw V r) :=
  tests (endsOf S) (fun z v ↦ Extreme (state M z v)) z

noncomputable def removed (M : SimpleGraph V) (S : Finset (Point V n)) (z : Draw V r) :
    Finset (Point V n) :=
  ((endsOf S).filter fun v ↦ Extreme (state M z v)).image Sum.inr

lemma ends_card (S : Finset (Point V n)) : (endsOf S).card ≤ S.card := by
  have hi : Function.Injective (Sum.inr : V → Point V n) := Sum.inr_injective
  rw [← card_image_of_injective (endsOf S) hi]
  exact card_le_card (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2)

lemma removed_card (M : SimpleGraph V) (S : Finset (Point V n)) (z : Draw V r) :
    ((removed M S z).card : ℝ) = extremes M S z := by
  rw [removed,card_image_of_injective _ Sum.inr_injective]
  rfl

lemma extreme_mean (M : SimpleGraph V) (S : Finset (Point V n)) (hr : 0 < r) :
    mean (weight (fun _ : Sym2 V ↦ mass r)) (extremes M S) = (endsOf S).card * (1/r:ℝ) := by
  apply tests_mean
  intro v _
  let f (s : State r) := if Extreme s then (1:ℝ) else 0
  have he := mean_coordinate (p := fun _ : Sym2 V ↦ mass r)
    (fun _ ↦ mass_sum hr) (key M v) (fun s ↦ f (orient M v r s))
  rw [mass_perm] at he
  refine he.trans ?_
  unfold mean f mass
  rw [← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,extreme_card hr]
  push_cast
  ring

lemma extreme_reads (M : SimpleGraph V) (S : Finset (Point V n)) :
    Reads (extremes (r := r) M S) (region M S) := by
  apply tests_reads
  intro x y he v hv
  unfold state
  rw [he _ (mem_image_of_mem _ hv)]

lemma extreme_changes (M : SimpleGraph V) (S : Finset (Point V n)) :
    Changes (extremes (r := r) M S) (region M S) (fun _ ↦ 4) := by
  apply tests_changes _ _ _ (fun k ↦ univ.filter fun v ↦ key M v = k)
    4 (fun k ↦ (key_card M k).trans (by decide))
  intro k x y he v _ hv
  have hk : key M v ≠ k := fun he ↦ hv (mem_filter.mpr ⟨mem_univ _,he⟩)
  unfold state
  rw [he _ hk]

end LinearArboricity.Cycles.StageRanks

/-!
Test the degree restrictions and the losses in all controls using one
family of random variables indexed by pairs of path ends.
-/

namespace LinearArboricity.Cycles.StageRanks

open Nibble Sampling LocalLemma Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {V I : Type u} [Fintype V] [Fintype I] {n r : ℕ} {M : SimpleGraph V}
    {A T : Fin n → SimpleGraph V} {w : Link V n → ℝ} {C : I → Finset (Point V n)}
    {m : I → ℝ} {h μ : ℝ}

abbrev Test (V I : Type u) (n r : ℕ) := Row V n r ⊕ I

noncomputable def items (T : Fin n → SimpleGraph V) (C : I → Finset (Point V n)) :
    Test V I n r → Finset V := Sum.elim (area T) (fun i ↦ endsOf (C i))

noncomputable def basis (M : SimpleGraph V) (T : Fin n → SimpleGraph V)
    (C : I → Finset (Point V n)) (i : Test V I n r) :=
  (items T C i).image (key M)

noncomputable def value (M : SimpleGraph V) (T : Fin n → SimpleGraph V)
    (C : I → Finset (Point V n)) : Test V I n r → Draw V r → ℝ :=
  Sum.elim (count M T) (fun i ↦ extremes M (C i))

noncomputable def budget (μ : ℝ) (m : I → ℝ) : Test V I n r → ℝ :=
  Sum.elim (fun _ ↦ μ) m

omit [Fintype I] in
lemma Sparse.ends (t : Sparse A T C h μ) (s : Scale h μ r) (x : V) :
    ((∑ j, (T j).degree x : ℕ) : ℝ) ≤ 2*μ := by
  have hh := (t.upper (.inr x)).trans s.doubled
  rw [path_degree] at hh
  exact hh

lemma Data.rows (a : Data M A w C m h μ) (t : Sparse A T C h μ) (s : Scale h μ r)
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

lemma Data.item_count (a : Data M A w C m h μ) (t : Sparse A T C h μ) (s : Scale h μ r)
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

lemma Data.columns (a : Data M A w C m h μ) (t : Sparse A T C h μ) (s : Scale h μ r)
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

end LinearArboricity.Cycles.StageRanks
