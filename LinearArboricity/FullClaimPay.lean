import LinearArboricity.PaymentSelection

/-! Payment local lemma in §10. The event cutoffs include the strict
ceilings in the manuscript. A successful outcome has positive
probability in the product of the actual payment laws. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k r : ℕ}
    {q t ε K ι : ℝ} {M : SimpleGraph V} {X : Finset V}
    {T : I → Task V k} {U : Finset (Finset V)}

private lemma neighborhood_threshold (hd : Pool.Large d) (hr : Transfer.Large r d)
    {s : ℝ} (hs : L4 d ^ 10 ≤ s) :
    2 * log (8 * overlap d r) ≤ (⌈s / (8 * L4 d)⌉₊ - 1:ℕ) ∧
    12 * (2 * s * (1 / L4 d ^ 2)) ≤ (⌈s / (8 * L4 d)⌉₊ - 1:ℕ) := by
  have hp := hd.pos
  have hu : 0 < s := lt_of_lt_of_le (pow_pos hp _) hs
  have hb : 2 * log d ^ 3 ≤ s / (8 * L4 d) := by
    rw [le_div_iff₀ (by positivity)]
    have he := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hr.pos.le (hd.log.trans (four_lower hd)) 3) hp.le
    have hh := mul_le_mul_of_nonneg_right (small_constant hd) (pow_nonneg hp.le 4)
    linarith only [he,hh,(pow_le_pow_right₀ hd.one (by decide : 5 ≤ 10)).trans hs,
      pow_nonneg hp.le 4]
  have hl : 12 * (2 * s * (1 / L4 d ^ 2)) ≤ s / (8 * L4 d) / 2 := by
    field_simp
    linarith only [small_constant hd]
  have hn := Nat.le_ceil (s / (8 * L4 d))
  have hz : 1 ≤ ⌈s / (8 * L4 d)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  rw [Nat.cast_sub hz,Nat.cast_one]
  have he := one_le_pow₀ (n := 3) hr.growth.log_degree.le
  constructor <;> linarith only [hn,he,hb,hl,overlap_log hr]

namespace Job

noncomputable def cutoff (d : ℕ) (q t K₀ ε : ℝ) : TestID U I k → ℕ :=
  Sum.elim (fun _ => ⌈K₀ * ε * log d ^ 6 / 8⌉₊)
    (fun z => ⌈scale q t z.2.2.1 / (8 * L4 d)⌉₊)

variable (p : ∀ i, Plan (T i)) (h : Inputs T d q t ε K ι X) (ht : Tests T M q t d r U)

include h ht

private lemma interval_threshold :
    intervalCap d K ε < ⌈(16384 * K) * ε * log d ^ 6 / 8⌉₊ := by
  have hp := mul_pos h.cost_pos h.positive
  have hz : 1 < log d ^ 6 := one_lt_pow₀ ht.growth.growth.log_degree (by decide)
  have hh : (Transfer.width d:ℝ) < 2 * log d ^ 6 := by
    unfold Transfer.width
    linarith only [hz,Nat.ceil_lt_add_one (by positivity : 0 ≤ log d ^ 6)]
  refine Nat.lt_ceil.mpr (lt_of_le_of_lt (Nat.floor_le (by positivity)) ?_)
  linarith only [mul_lt_mul_of_pos_left hh hp]

private lemma neighborhood_load (i : I) (c : Fin k) (a : Bool) (v : V) :
    12 * ∑ w, prob (draw p d X) (localHit p i c a v) w ≤
      (⌈scale q t a / (8 * L4 d)⌉₊ - 1:ℕ) := by
  let S := ((T i).links a).neighborFinset v
  have hh (w : Job p) : prob (draw p d X) (localHit p i c a v) w ≤
      ∑ u ∈ S, prob (draw p d X) (lost p i c u) w :=
    prob_union _ (law p h w).nonneg fun _ _ he => he
  refine le_trans ?_ (neighborhood_threshold h.large ht.growth (ht.minimum a)).2
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (sum_le_sum (s := univ) (fun w _ => hh w)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (s := S) (fun u _ => color p h i c u)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (ht.degree i a v) (by positivity)

/-- The three families of bad events are absent simultaneously with
positive probability. The constant K₀ can be chosen to be 16384K. -/
theorem paylocal :
    0 < ∑ x : Job p → V × V with
      (∀ v, (univ.filter fun w => unitHit p M v w (x w)).card ≤ 1) ∧
      (∀ i : TestID U I k, (univ.filter fun w => hit p M i w (x w)).card <
        cutoff d q t (16384 * K) ε i), ∏ w, draw p d X w (x w) := by
  let N := fun i : TestID U I k => cutoff d q t (16384 * K) ε i - 1
  have hi := interval_threshold h ht
  have hf : intervalCap d K ε ≤ ⌈(16384 * K) * ε * log d ^ 6 / 8⌉₊ - 1 := by omega
  have hN (i : TestID U I k) : 2 * log (8 * overlap d r) ≤ (N i : ℝ) := by
    rcases i with Y|⟨j,c,a,v⟩
    · exact (interval_cap h ht.growth).1.trans (Nat.cast_le.mpr hf)
    · exact (neighborhood_threshold h.large ht.growth (ht.minimum a)).1
  have hu (w : Job p) (e : V × V) (_ : 0 < draw p d X w e) :
      (univ.filter fun v => unitHit p M v w e).card ≤ 4 := by
    have hh : (univ.filter fun v => unitHit p M v w e) = Transfer.mark M (edge e) := by
      ext
      simp [unitHit]
    rw [hh]
    exact mark_size ht.matching e
  have h₁ (v : V) : ∑ w, prob (draw p d X) (unitHit p M v) w ≤ 1 / 256 :=
    (unit_load p h ht v).trans (by linarith only [h.small])
  have h₂ (i : TestID U I k) : 12 * ∑ w, prob (draw p d X) (hit p M i) w ≤ (N i : ℝ) := by
    rcases i with Y|⟨j,c,a,v⟩
    · exact (interval_load p h ht Y).trans (Nat.cast_le.mpr hf)
    · exact neighborhood_load p h ht j c a v
  obtain ⟨x,hx,hv,hy⟩ := mixed (B := overlap d r)
    (fun w => (law p h w).nonneg) (fun w => (law p h w).total)
    (by have := ht.growth.cover.pos; unfold overlap; positivity)
    hu (fun w e _ => hit_count p h ht w e) hN h₁ h₂
  have hl (i : TestID U I k) : 0 < cutoff d q t (16384 * K) ε i := by
    rcases i with Y|⟨j,c,a,v⟩
    · exact lt_of_le_of_lt (Nat.zero_le _) hi
    · have hp := h.large.pos
      have hh := lt_of_lt_of_le (pow_pos hp _) (ht.minimum a)
      exact Nat.ceil_pos.mpr (div_pos hh (by positivity))
  refine sum_pos' (fun y _ => prod_nonneg fun w _ => (law p h w).nonneg _) ?_
  refine ⟨x,mem_filter.mpr ⟨mem_univ _,hv,fun i => ?_⟩,prod_pos (fun w _ => hx w)⟩
  have := hy i
  have := hl i
  unfold N at *
  omega

end Job
end LinearArboricity.Payment
