import LinearArboricity.PrimeSealed
import LinearArboricity.PrimePrepare

/-! Any full component that could obstruct signing has many
clean edges. Sparse induced subgraphs force its order to exceed
the threshold used by the transfer lemma. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Separation Terminal Potential

universe u

variable {V : Type u} [Fintype V] {k p r n : ℕ} {G F H D : SimpleGraph V}
    {X W Z Y : Finset V} {R : V → Finset V}

lemma large_window (hp : Transfer.Large r p) :
    (p^Transfer.r0)^12 ≤ 2^(Free.girth p/2) := by
  have hh : (1:ℝ)/2 ≤ log 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at this
    linarith
  have hu : log p ^ 4 ≤ (Free.girth p:ℝ) :=
    (pow_le_pow_right₀ (by linarith only [hp.log] : 1 ≤ log p) (by decide : 4 ≤ 30)).trans
      (Nat.le_ceil _)
  have he : (Free.girth p:ℝ) < 2*((Free.girth p/2:ℕ):ℝ)+2 := by
    exact_mod_cast (show Free.girth p < 2*(Free.girth p/2)+2 by omega)
  have hq : (10:ℝ)^9 * log p ≤ log p ^ 4 := by
    rw [pow_succ (log p) 3]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (10:ℝ)^9 ≤ 1000^3).trans
      (pow_le_pow_left₀ (by norm_num) hp.log 3)) hp.pos.le
  apply Nat.cast_le (α := ℝ) |>.mp
  have := hp.cover.pos
  rw [← pow_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    ← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Nat.cast_mul]
  norm_num [Transfer.r0]
  linarith only [hp.log,hu,he,hq,
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (Free.girth p/2))]

lemma full_kernel (D : SimpleGraph V) :
    Kernel D univ univ (fun _ => 0) 0 :=
  ⟨Subset.refl _,fun _ _ => Nat.cast_nonneg _,fun _ _ _ _ => le_rfl,
    by simp,by simp⟩

lemma critical_block (hs : H ≤ G) (hh : H ≤ F)
    (hc : ∀ x, (Separation.critical F D univ X (fun _ => 0) (Free.girth p) x).card ≤ 2)
    (hr : Recent G Z n) (hn : n ≤ 2) (x : V) :
    degIn H (X ∪ Z) x ≤ 10 := by
  have hx : degIn H X x ≤ 2 := by
    refine le_trans (card_le_card ?_) (hc x)
    intro y hy
    obtain ⟨hy,hz⟩ := mem_inter.mp hy
    exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr (hh ((mem_neighborFinset _ _ _).mp hy)),
      Or.inr (Or.inr hz)⟩
  have hz : degIn H Z x ≤ 4*n := by
    refine le_trans (card_le_card (inter_subset_inter ?_ (Subset.refl _))) (hr x)
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,.cons (hs ((mem_neighborFinset _ _ _).mp hy)) .nil,
      by simp⟩
  unfold degIn at *
  rw [inter_union_distrib_left]
  exact (card_union_le _ _).trans (by omega)

lemma Tight.many (h : Tight H R k W) (hp : Transfer.Large r p)
    (hr : Request H R k) (hk : 100 ≤ k)
    (hs : H ≤ D)
    (hc : ∀ x, (Separation.critical H D univ X (fun _ => 0) (Free.girth p) x).card ≤ 2)
    (hb : ∀ x, degIn H Y x ≤ 10) :
    (p^Transfer.r0)^12 ≤ (candidates H W Y).card := by
  have hh (v) (hv : v ∈ W) : 40 ≤ degIn H W v := by
    have he : H.neighborFinset v ⊆ (H.neighborFinset v ∩ W) ∪ attached R v := by
      intro y hy
      by_cases ha : y ∈ attached R v
      · exact mem_union_right _ ha
      exact mem_union_left _ (mem_inter.mpr ⟨hy,h.closed v hv y ((mem_neighborFinset _ _ _).mp hy) ha⟩)
    have ht : 2*k ≤ degIn H W v + (attached R v).card :=
      (h.full _ hv).ge.trans ((card_le_card he).trans (card_union_le _ _))
    apply Nat.cast_le (α := ℝ) |>.mp
    have hu := (Nat.cast_le (α := ℝ)).mpr ht
    have hx := (Nat.cast_le (α := ℝ)).mpr hk
    push_cast at hu hx ⊢
    linarith only [hr.load v,hu,hx]
  have hw : 40 * W.card ≤ ∑ v ∈ W, degIn H W v := by
    simpa only [sum_const,smul_eq_mul,mul_comm] using sum_le_sum hh
  have hW : (p^Transfer.r0)^12 ≤ W.card := by
    by_contra! hsmall
    have ht := sparse_positions (full_kernel D) (G := H) (fun _ _ _ _ ha => hs ha) hc
      (Nat.mul_div_le (Free.girth p) 2) (hsmall.trans_le (large_window hp))
    have := card_pos.mpr h.inhabited
    omega
  have he : ∑ v ∈ W, degIn H Y v ≤ 10*W.card :=
    (sum_le_sum (fun v _ => hb v)).trans_eq (by rw [sum_const,smul_eq_mul,mul_comm])
  have := clean_count H W Y
  omega

end LinearArboricity.Payment.Prime
