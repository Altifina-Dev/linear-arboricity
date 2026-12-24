import LinearArboricity.PaymentBoardBranch
import LinearArboricity.PaymentOrder
import LinearArboricity.FullCoarseReady

/-! Proposition 9.2(2). Orient the whole ball by the peeling order,
breaking its ties with the one local order fixed before the splits.
Only real edges of the individual groups count against the bound. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Splitting
open Scale Payment Payment.Coarse Body Potential

universe u

variable {V : Type u} [Fintype V] {G H L N : SimpleGraph V}
    {U X : Finset V} {q d s K k l : ℕ} {a : V → V → ℕ} {r : V → ℕ}
    {A : Finset (Finset V)} {P : Finset (SimpleGraph V)} {ks : List ℕ}
    {T : Finset (Sym2 V)} {m : ℝ} {o : V → V → Bool}

def precedes (r b : V → ℕ) (u v : V) := r u < r v ∨ (r u = r v ∧ b u < b v)

noncomputable def leaving (H : SimpleGraph V) (X : Finset V)
    (p : V → V → Prop) (u : V) :=
  (H.neighborFinset u ∩ X).filter (p u)

def WithinRate (H : SimpleGraph V) (X : Finset V) (p : V → V → Prop) (d k : ℕ) :=
  ∀ v ∈ X, ((leaving H X p v).card : ℝ) ≤ k * L2 d ^ (-(1:ℝ)/5)

def OrientedGroups (G H : SimpleGraph V) (d s : ℕ) (ks : List ℕ)
    (R : Finset (Sym2 V)) (F : Fin ks.length → Finset (Sym2 V)) :=
  ∀ x : V, ∃ p : V → V → Prop,
    (∀ u ∈ ball G x (radius d), ∀ v ∈ ball G x (radius d),
      G.Adj u v → (p u v ↔ ¬ p v u)) ∧
    WithinRate (portion H R) (ball G x (radius d)) p d s ∧
    ∀ i, WithinRate (portion H (F i)) (ball G x (radius d)) p d (ks.get i)

theorem rates (hd : Transfer.Large K d) (hp : Pool.Large d)
    (hk : Stage.minimum d ≤ k) (hl : (l:ℝ) ≤ 10*log d) :
    max (outBound d l k) (3/L2 d * k + 16) ≤ k * L2 d ^ (-(1:ℝ)/5) := by
  have hv := hp.regular.pos
  have hu : 1024 ≤ L2 d := by
    refine le_trans ?_ hp.sizes.log_le
    exact (by norm_num : (1024:ℝ) ≤ 1000 ^ 2).trans
      ((pow_le_pow_left₀ (by norm_num) hd.log 2).trans
        (pow_le_pow_right₀ hp.sizes.log_degree.le (by decide)))
  have hh : 32 ≤ L2 d ^ ((1:ℝ)/2) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) hv.le).mpr (by linarith only [hu])
  have hg (n : ℕ) (hn : n ≤ 4999) : L2 d ^ n ≤ k / L2 d := by
    rw [le_div_iff₀ hv,← pow_succ]
    exact ((pow_le_pow_right₀ hp.regular.one (show n+1 ≤ 5000 by omega)).trans
      hp.separate).trans (Payment.minimum_four hp hk)
  have he := (pow_le_pow_left₀ hd.pos.le hp.log 199).trans (hg _ (by decide))
  have h0 : 1 ≤ (k:ℝ)/L2 d := by simpa using hg 0 (by decide)
  have ht : 1+toll d l ≤ 2 := by
    have hu' : 160/log d ≤ 1 := (div_le_one hd.pos).mpr (by linarith only [hd.log])
    linarith only [hu',toll_le hd hl]
  refine le_trans (b := 32*((k:ℝ)/L2 d)) (max_le ?_ ?_) ?_
  · have h1 := mul_le_mul_of_nonneg_right ht (show (0:ℝ) ≤ 8*k/L2 d^10 by positivity)
    have h2 := div_le_div_of_nonneg_left (show 0 ≤ 8*(k:ℝ) by positivity) hv
      (le_self_pow₀ hp.regular.one (by decide : 10 ≠ 0))
    unfold outBound
    simp only [div_eq_mul_inv] at h1 h2 he ⊢
    linarith only [h1,h2,he]
  · simp only [div_eq_mul_inv] at h0 ⊢
    linarith only [h0]
  · have hr := Real.rpow_le_rpow_of_exponent_le hp.regular.one
      (show (1:ℝ)/2 ≤ -(1:ℝ)/5 + 1 by norm_num)
    rw [Real.rpow_add hv,Real.rpow_one] at hr
    refine (mul_le_mul_of_nonneg_right (hh.trans hr) (by positivity : 0 ≤ (k:ℝ)/L2 d)).trans_eq ?_
    field_simp

theorem Branch.oriented (h : Branch G H N U X d k l m a o T (T ∩ kernelSet H U))
    (hf : Front H U r d k T (T ∩ kernelSet H U)) (ho : Kernel H univ U r (d/L2 d))
    (hd : Transfer.Large K d) (hp : Pool.Large d)
    (hk : Stage.minimum d ≤ k) (hl : (l:ℝ) ≤ 10*log d) (x : V) :
    WithinRate (portion H T) (ball G x (radius d)) (precedes r (a x)) d k := by
  intro v hv
  refine le_trans ?_ (rates hd hp hk hl)
  by_cases hn : v ∈ U
  · refine le_trans ?_ (le_max_left _ _)
    let Z := leaving (portion H T) (ball G x (radius d)) (precedes r (a x)) v
    have hh : Z.image (fun y => s(v,y)) ⊆ rows G H d a (T ∩ kernelSet H U) (x,v) := by
      intro e he
      obtain ⟨y,hy,rfl⟩ := mem_image.mp he
      obtain ⟨h0,h1⟩ := mem_filter.mp hy
      obtain ⟨h2,h3⟩ := mem_inter.mp h0
      have ha := (mem_neighborFinset _ _ _).mp h2
      have hh := h1.resolve_left (not_lt_of_ge (ho.last y (mem_univ _) _ hn))
      have hu : y ∈ U := by
        by_contra ht
        exact ha.ne (ho.strict y (mem_univ _) ht v (mem_univ _) hh.1.symm).symm
      have hy : s(v,y) ∈ T ∩ kernelSet H U :=
        mem_inter.mpr ⟨ha.2,mem_kernelSet.mpr ⟨ha.1,hn,hu⟩⟩
      letI : DecidableEq (Sym2 V) := rankDec
      exact mem_inter.mpr ⟨mem_out.mpr ⟨hv,y,h3,ha.1,hh.2,rfl⟩,hy⟩
    have hu := card_le_card hh
    rw [card_image_of_injective] at hu
    · exact (Nat.cast_le.mpr hu).trans (h.orient _)
    · intro y z hyz
      rcases Sym2.eq_iff.mp hyz with h|h
      · exact h.2
      · exact h.2.trans h.1
  · refine le_trans ?_ (le_max_right _ _)
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hf.total h.kernel v hn)
    intro y hy
    obtain ⟨h0,h1⟩ := mem_filter.mp hy
    have h2 := (mem_inter.mp h0).1
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨h2,mem_univ _⟩,h1.resolve_right (fun ht =>
      ((mem_neighborFinset _ _ _).mp h2).ne (ho.strict v (mem_univ _) hn y (mem_univ _) ht.1))⟩

end LinearArboricity.Splitting
