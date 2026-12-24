import LinearArboricity.ClusterCandidates
import LinearArboricity.Many

/-! The simultaneous choice in §2.4, Step 3. Use 16 times the rounded
conflict bound as the block size. The stronger constant is absorbed by γ. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cluster

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {d q : ℕ} {θ γ ρ : ℝ}
  {S R : Finset (Pair V)} {D : Pair V → Finset V} {s : Pair V → ℕ}
  {M : Pair V → V → Finset V} {P : Pair V} {F : Fin q → SimpleGraph V} {r : Fin q}
  {T : Finset (Candidate V q)}

noncomputable def Quota (G : SimpleGraph V) (S R : Finset (Pair V)) (d : ℕ)
    (F : Fin q → SimpleGraph V) (P : Pair V) : ℕ :=
  if P ∈ R ∧ oddCount F P.1 < need G S d P then need G S d P + 1 else 0

noncomputable def GroupSize (T : Finset (Candidate V q)) (P : Pair V) : ℕ :=
  (T.filter fun e => e.part = P).card

structure Chosen (G : SimpleGraph V) (S : Finset (Pair V)) (d : ℕ)
    (D : Pair V → Finset V) (M : Pair V → V → Finset V) (R : Finset (Pair V))
    (F : Fin q → SimpleGraph V) (r : Fin q) (T : Finset (Candidate V q)) : Prop where
  good : ∀ e ∈ T, Remaining G S d D M R F r e
  apart : (T : Set (Candidate V q)).Pairwise fun e f => ¬Conflict e f

theorem representatives (a : AfterExchanges G S d θ γ D s M R F r)
    (h : Scales θ γ ρ d) (hg : 2000000 * γ ≤ θ ^ 2)
    (T : Finset (Candidate V q))
    (hT : ∀ e ∈ T, Remaining G S d D M R F r e)
    (hc : ∀ P ∈ R, oddCount F P.1 < need G S d P →
      θ ^ 2 / 6000 * d * s P ≤ (GroupSize T P : ℝ))
    (hr : ∀ e ∈ T, ((T.filter fun f => Conflict e f).card : ℝ) ≤ 8 * γ * d) :
    ∃ B, Chosen G S d D M R F r B ∧ ∀ P, GroupSize B P = Quota G S R d F P := by
  let n := ⌊8 * γ * d⌋₊
  have hp := h.toLarge.positive
  have ht := h.positive
  have h1 : 1 ≤ n := by
    refine Nat.le_floor ?_
    have he := mul_le_mul_of_nonneg_right h.small (mul_pos ht hp).le
    push_cast
    linarith only [he, h.additive]
  have hsize (P) : Quota G S R d F P * (16 * n) ≤ GroupSize T P := by
    unfold Quota
    split
    · rename_i hP
      have hb := a.blocks P (a.active P hP.1).1 (a.active P hP.1).2
      have hq : need G S d P + 1 ≤ 2 * s P := by
        have := hP.2
        have := hb.scale
        omega
      have hq' : ((need G S d P + 1 : ℕ) : ℝ) ≤ 2 * s P := by exact_mod_cast hq
      have hn : (n : ℝ) ≤ 8 * γ * d := Nat.floor_le (by positivity)
      apply Nat.cast_le (α := ℝ) |>.mp
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      refine le_trans (mul_le_mul hq' (mul_le_mul_of_nonneg_left hn
        (by norm_num : (0 : ℝ) ≤ 16)) (by positivity) (by positivity)) ?_
      have hb' : 1536000 * γ ≤ θ ^ 2 := by linarith only [ht, hg]
      have he := mul_le_mul_of_nonneg_right hb' (show (0 : ℝ) ≤ d * (s P : ℝ) by positivity)
      linarith only [he, hc P hP.1 hP.2]
    · simp
  have hsymm : Symmetric (Conflict (V := V) (q := q)) := by
    rintro e f (h' | ⟨h', he⟩)
    · exact .inl h'.symm
    · exact .inr ⟨h'.symm, he.imp Eq.symm Eq.symm⟩
  obtain ⟨B, hB, hcount, hpair⟩ := Transversal.many T Candidate.part (Quota G S R d F)
    Conflict hsymm (m := 16 * n) (r := n) (by omega) le_rfl (by
      intro i
      unfold GroupSize at hsize
      convert hsize i using 3)
    (fun e he => Nat.le_floor (hr e he))
  refine ⟨B, ⟨fun e he => hT e (hB he), hpair⟩, fun i => ?_⟩
  unfold GroupSize
  convert hcount i using 3

end LinearArboricity.Cluster
