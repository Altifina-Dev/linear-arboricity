import LinearArboricity.WaitingTransferGraph
import LinearArboricity.WaitingProtectMeasures

/-! The separation lemma of §9.1.4 with the edge and measure tests indexed
by arbitrary finite types. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Transfer
open Protect

universe u

variable {V : Type u} [Fintype V] {I J : Type*} [Fintype I] [Fintype J]
    {G M : SimpleGraph V} {d K : ℕ} {P : Finset (Sym2 V)}
    {ψ : I → ↥P → ℝ} {μ : J → V → ℝ} {R : J → ℝ} {T : Finset (Finset V)}

noncomputable local instance (priority := 2500) decEdge {W : Type*}
    (E : Finset (Sym2 W)) : DecidableEq ↥E := fun _ _ => Classical.propDecidable _

structure Tests (P : Finset (Sym2 V)) (ψ : I → ↥P → ℝ) (d : ℕ) : Prop where
  test : ∀ i, Test (ψ i) (scale d)
  support : ∀ i, ((univ.filter fun e => 0 < ψ i e).card : ℝ) ≤ limit d
  overlap : ∀ e, ((univ.filter fun i => 0 < ψ i e).card : ℝ) ≤ limit d

noncomputable def blocked (M : SimpleGraph V) (B : Finset ↥P) :=
  B.biUnion fun e => mark M e.val

structure Round (G M : SimpleGraph V) (P : Finset (Sym2 V)) (ψ : I → ↥P → ℝ)
    (T : Finset (Finset V)) (d : ℕ) (B : Finset ↥P) : Prop where
  separate : ∀ e ∈ B, ∀ f ∈ B, f ∈ near G P e → f = e
  lower : ∀ i, 1 / scale d ^ 3 ≤ ∑ e ∈ B, ψ i e
  upper : ∀ C ∈ T, ((C ∩ blocked M B).card : ℝ) ≤ (Transfer.width d : ℝ) / log d ^ 3

lemma Eligible.blocked_card (h : Eligible G M P d) (B : Finset ↥P) (C : Finset V) :
    (C ∩ blocked M B).card ≤ 4 * (touching M P C ∩ B).card := by
  have hs : C ∩ blocked M B ⊆ (touching M P C ∩ B).biUnion fun e => mark M e.val := by
    intro v hv
    obtain ⟨hc, h'⟩ := mem_inter.mp hv
    obtain ⟨e, he, hx⟩ := mem_biUnion.mp h'
    exact mem_biUnion.mpr ⟨e, mem_inter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _, v, hc, hx⟩, he⟩, hx⟩
  refine le_trans (card_le_card hs) (card_biUnion_le.trans
    ((sum_le_sum (s := touching M P C ∩ B) (fun e _ => h.mark_card e.val)).trans ?_))
  rw [sum_const, smul_eq_mul, mul_comm]

lemma Large.hit_rows (h : Large K d) :
    2 * (Transfer.width d : ℝ) * d ≤ exp (10 * Transfer.height d) := by
  have hw : (Transfer.width d : ℝ) ≤ d := by exact_mod_cast h.width
  have hp := h.pos
  have he : (d : ℝ)^3 ≤ exp (10 * Transfer.height d) := by
    rw [← Real.log_le_iff_le_exp (by have := h.cover.pos; positivity), Real.log_pow,
      Nat.cast_ofNat, Transfer.height]
    nlinarith only [h.log]
  linarith only [he, mul_le_mul_of_nonneg_right hw (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    h.cover.pos.le), mul_le_mul_of_nonneg_right h.two (sq_nonneg (d : ℝ))]

lemma Large.hit_cols (h : Large K d) :
    4 * (d : ℝ)^K ≤ exp (10 * Transfer.height d) / 2 := by
  rw [le_div_iff₀ (by norm_num)]
  have he : (d : ℝ) ^ K * d ≤ exp (10 * Transfer.height d) := by
    have := h.cover.pos
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul
      (pow_pos this _).ne' this.ne', Real.log_pow, Transfer.height]
    linarith only [mul_le_mul_of_nonneg_right h.control.2.1 h.pos.le,
      mul_le_mul_of_nonneg_right h.log h.pos.le, sq_nonneg (Real.log d)]
  have hd : (8 : ℝ) ≤ d := by exact_mod_cast (show 8 ≤ d from le_trans (by decide) h.cover.degree)
  linarith only [he, mul_le_mul_of_nonneg_left hd (pow_nonneg h.cover.pos.le K)]

omit [Fintype J] in
lemma Eligible.touch_overlap (h : Eligible G M P d) (t : Intervals μ d K T) (e : ↥P) :
    (univ.filter fun C : ↥T => e ∈ touching M P C.val).card ≤ 4 * d ^ K := by
  let F v := T.filter fun C => v ∈ C
  have hu : (univ.filter fun C : ↥T => e ∈ touching M P C.val).card ≤
      ((mark M e.val).biUnion F).card := by
    refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h' => Subtype.ext h')
    intro C hC
    obtain ⟨v, hv, he⟩ := (mem_filter.mp (mem_filter.mp hC).2).2
    exact mem_biUnion.mpr ⟨v, he, mem_filter.mpr ⟨C.property, hv⟩⟩
  refine hu.trans (card_biUnion_le.trans ((sum_le_sum (s := mark M e.val)
    (fun v _ => t.overlap v)).trans ?_))
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (h.mark_card _)

omit [Fintype J] in
theorem separate (hd : Large K d) (h : Eligible G M P d) (ht : Tests P ψ d)
    (t : Intervals μ d K T) : ∃ B, Round G M P ψ T d B := by
  let S := fun C : ↥T => touching M P C.val
  have hs (C : ↥T) : ((S C).card : ℝ) ≤ 2 * (Transfer.width d : ℝ) * d := by
    rw [← t.size C.val C.property]
    exact_mod_cast h.touch_card C.val
  have hh : Inputs (near G P) ψ S (scale d) (Transfer.height d) (log d) (allowance d) (limit d) :=
    ⟨h.neighbors hd, ht.test, hd.height, hd.pos.le, hd.budget, fun C => hd.hits (hs C),
      hd.capacity, ht.support, ht.overlap, fun C => (hs C).trans hd.hit_rows,
      fun e => le_trans (by exact_mod_cast h.touch_overlap t e) hd.hit_cols⟩
  obtain ⟨B, hb, hl, hu⟩ := hh.separate
  refine ⟨B, hb, hl, ?_⟩
  intro C hc
  have he : ((touching M P C ∩ B).card : ℝ) ≤ allowance d := hu ⟨C, hc⟩
  have hh' : ((C ∩ blocked M B).card : ℝ) ≤ 4 * (touching M P C ∩ B).card :=
    by exact_mod_cast h.blocked_card B C
  refine hh'.trans ((mul_le_mul_of_nonneg_left he (by norm_num)).trans ?_)
  unfold allowance
  exact le_of_eq (by ring)

end LinearArboricity.Transfer
