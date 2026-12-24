import LinearArboricity.ClusterApply
import LinearArboricity.ClusterScale

/-! Occurrences of one color on a cluster and its distinguished subset. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cluster
universe u

variable {V : Type u} [Fintype V] {G L : SimpleGraph V} {d q : ℕ} {θ γ ρ : ℝ}
  {S R : Finset (Pair V)} {D : Pair V → Finset V} {s : Pair V → ℕ}
  {M : Pair V → V → Finset V} {P : Pair V} {I : Finset V}

lemma Limited.estimate (h : Limited G L I (d / 5)) (hd : 30 ≤ d)
    (ht : √((∑ x ∈ I, G.degree x : ℕ) : ℝ) ≤ (d : ℝ) / 100) :
    ((∑ x ∈ I, L.degree x : ℕ) : ℝ) ≤ 5 * √((∑ x ∈ I, G.degree x : ℕ) : ℝ) + 4 := by
  let e := ∑ x ∈ I, G.degree x
  let r := ⌈√(e : ℝ)⌉₊
  let a := d / 5
  have ha : d ≤ 6 * a := by unfold a; omega
  have hp : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by unfold a; omega)
  have he : (e : ℝ) = √(e : ℝ) * √(e : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
  have hr : √(e : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
  have hev : e ≤ r * r := by
    have hu := mul_self_le_mul_self (sqrt_nonneg _) hr
    rw [← he] at hu
    exact_mod_cast hu
  have hdiv : ((4 * e / a : ℕ) : ℝ) ≤ √(e : ℝ) := by
    have hmul : ((4 * e / a : ℕ) : ℝ) * a ≤ 4 * (e : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (4 * e) a
    have h1 : 4 * √(e : ℝ) ≤ a := by
      have ha' : (d : ℝ) ≤ 6 * a := by exact_mod_cast ha
      change √(e : ℝ) ≤ (d : ℝ) / 100 at ht
      linarith only [ha', ht, hp]
    apply le_of_mul_le_mul_right _ hp
    linarith only [hmul, he, mul_le_mul_of_nonneg_right h1 (sqrt_nonneg (e : ℝ))]
  have hceil : (r : ℝ) < √(e : ℝ) + 1 := Nat.ceil_lt_add_one (sqrt_nonneg _)
  have hc : ((∑ x ∈ I, L.degree x : ℕ) : ℝ) ≤ ((4 * e / a : ℕ) : ℝ) + 4 * r := by
    exact_mod_cast h r hev
  change _ ≤ 5 * √(e : ℝ) + 4
  linarith only [hc, hdiv, hceil]

lemma Selection.root_le (hs : Selection G d θ (θ / 2) ρ S) (hρ : 4 * √ρ ≤ γ ^ 4)
    (hp : P ∈ S) (hi : I ⊆ P.1) :
    √((∑ x ∈ I, (exterior G S).degree x : ℕ) : ℝ) ≤ γ ^ 2 * d := by
  have he : (∑ x ∈ I, (exterior G S).degree x) ≤ cutSize G P.1 := by
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset hi)
    intro x hx
    have hn : x ∉ free S := fun hw => mem_free.mp hw P hp (hi hx)
    rw [exterior_degree _ hn]
    refine card_le_card fun y hy => ?_
    obtain ⟨ha, hm⟩ := mem_inter.mp hy
    exact mem_sdiff.mpr ⟨ha, mem_free.mp hm P hp⟩
  apply (Real.sqrt_le_left (by positivity)).mpr
  refine le_trans (Nat.cast_le.mpr he) ((hs.part P hp).cut.trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hρ (sq_nonneg (d : ℝ))]

lemma Plan.block_root (p : Plan G S d θ (threshold d γ) D s M R)
    (hs : Selection G d θ (θ / 2) ρ S) (hd : Large θ γ d) (hp : P ∈ S)
    (hn : 0 < need G S d P) :
    5 * √((∑ x ∈ D P, (exterior G S).degree x : ℕ) : ℝ) ≤ 8 * (d : ℝ) ^ (0.75 : ℝ) * s P := by
  have b := p.blocks P hp hn
  have h1 : ((∑ x ∈ D P, (exterior G S).degree x : ℕ) : ℝ) ≤
      2 * d * √(d : ℝ) * s P := by
    rw [Nat.cast_sum]
    refine le_trans (sum_le_sum fun x hx => ?_) b.total
    exact (congrArg (fun n : ℕ => (n : ℝ)) (exterior_degree G
      (show x ∉ free S from fun hw => mem_free.mp hw P hp (p.subset hs hp hx)))).le
  have h2 : (d : ℝ) * √(d : ℝ) = ((d : ℝ) ^ (0.75 : ℝ)) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg d),
      show (0.75 : ℝ) * ((2 : ℕ) : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hd.positive, Real.rpow_one]
  rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 5)]
  apply (Real.sqrt_le_left (by positivity)).mpr
  have hs' : (1 : ℝ) ≤ s P := by exact_mod_cast hn.trans_le b.scale
  have h3 : 2 * (s P : ℝ) ≤ 64 / 25 * (s P : ℝ) ^ 2 := by
    nlinarith only [hs']
  linarith only [h1, mul_le_mul_of_nonneg_left h3 (sq_nonneg ((d : ℝ) ^ (0.75 : ℝ))),
    congrArg (fun z : ℝ => z * s P) h2]

lemma small_gamma (hγ : 0 < γ) (hγ' : γ ≤ 1 / 20) :
    γ ^ 2 * d ≤ (d : ℝ) / 100 := by
  have ha := pow_le_pow_left₀ hγ.le hγ' 2
  linarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg d),
    Nat.cast_nonneg (α := ℝ) d]

lemma Plan.occurrences (p : Plan G S d θ (threshold d γ) D s M R)
    (hs : Selection G d θ (θ / 2) ρ S) (hd : Large θ γ d)
    (hγ : 0 < γ) (hγ' : γ ≤ 1 / 20) (hρ : 4 * √ρ ≤ γ ^ 4)
    (hl : ∀ I ∈ pieces S D, Limited (exterior G S) L I (d / 5)) (hp : P ∈ S) :
    ((∑ x ∈ P.1, L.degree x : ℕ) : ℝ) ≤ 10 * γ ^ 2 * d + 8 ∧
      (0 < need G S d P →
        ((∑ x ∈ D P, L.degree x : ℕ) : ℝ) ≤ 6 * γ * threshold d γ (s P)) := by
  have hb (I) (hi : I ∈ pieces S D) (hu : I ⊆ P.1) :=
    (hl I hi).estimate hd.degree ((hs.root_le hρ hp hu).trans (small_gamma hγ hγ'))
  have hsub := p.subset hs hp
  have hD := hb (D P) (mem_biUnion.mpr ⟨P, hp, mem_insert_self _ _⟩) hsub
  have h1 := hs.root_le hρ hp hsub
  constructor
  · have hc : P.1 \ D P ⊆ P.1 := sdiff_subset
    have hC := hb _ (mem_biUnion.mpr ⟨P, hp, mem_insert_of_mem (mem_singleton_self _)⟩) hc
    have h2 := hs.root_le hρ hp hc
    rw [← sum_sdiff hsub, Nat.cast_add]
    linarith only [h1, h2, hD, hC]
  · intro hn
    have hpos := hn.trans_le (p.blocks P hp hn).scale
    unfold threshold
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 6 * γ)]
    apply le_min
    · linarith only [hD, h1, hd.additive]
    · have h2 := p.block_root hs hd hp hn
      have h3 := hd.threshold_lower hpos
      linarith only [hD, h2, h3, (show 0 ≤ γ * ((d : ℝ) ^ (0.9 : ℝ) * s P) by positivity)]

end LinearArboricity.Cluster
