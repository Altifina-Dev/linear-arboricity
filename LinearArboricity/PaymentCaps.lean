import LinearArboricity.PaymentLoads

/-! Integer caps for interval and neighborhood tests. We use a
single numerical bound on the number of tests to which any one
choice can contribute. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ} {q t ε K ι : ℝ} {M G H : SimpleGraph V} {X Y S : Finset V}
    {T : I → Task V k} {r : ℕ} {v u : V} {j : I} {c : Fin k}

noncomputable def overlap (d r : ℕ) : ℝ := 8 * (d:ℝ)^(r+1)

noncomputable def intervalCap (d : ℕ) (K ε : ℝ) :=
  ⌊1024 * (K * ε) * Transfer.width d⌋₊

noncomputable def neighborCap (d : ℕ) (s : ℝ) := ⌊s / L4 d⌋₊

lemma overlap_log (h : Transfer.Large r d) : 2 * log (8 * overlap d r) ≤ log d ^ 3 := by
  have hp := h.cover.pos
  have hl := h.log
  have h1 := h.growth.log_degree.le
  rw [overlap, ← mul_assoc, Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Nat.cast_add, Nat.cast_one]
  have hh : log ((8:ℝ) * 8) ≤ 63 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8 * 8)]
  have he : log d ≤ log d ^ 2 := by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 2)
  linarith only [hh, he, hl, mul_le_mul_of_nonneg_right h.control.2.1 h.pos.le,
    mul_le_mul_of_nonneg_right hl (sq_nonneg (log d))]

lemma interval_cap (h : Inputs T d q t ε K ι X) (hr : Transfer.Large r d) :
    2 * log (8 * overlap d r) ≤ (intervalCap d K ε : ℝ) ∧
    12 * (Transfer.width d * (48 * (K * ε))) ≤ (intervalCap d K ε : ℝ) := by
  have hp := hr.pos
  have hu : log d ^ 3 ≤ K * ε * Transfer.width d := by
    have hh : 1 / log d ^ 3 ≤ K * ε :=
      h.eps.trans (le_mul_of_one_le_left h.positive.le h.cost)
    refine le_trans ?_ (mul_le_mul hh (Nat.le_ceil _) (pow_nonneg hp.le 6)
      (mul_nonneg h.cost_pos.le h.positive.le))
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
  have hn := Nat.lt_floor_add_one (1024 * (K * ε) * Transfer.width d)
  have he := one_le_pow₀ (n := 3) hr.growth.log_degree.le
  unfold intervalCap
  constructor <;> linarith only [hu, he, hn, overlap_log hr]

lemma neighbor_cap (hd : Pool.Large d) (hr : Transfer.Large r d)
    {s : ℝ} (hs : L4 d ^ 10 ≤ s) :
    2 * log (8 * overlap d r) ≤ (neighborCap d s : ℝ) ∧
    12 * (2 * s * (1 / L4 d ^ 2)) ≤ (neighborCap d s : ℝ) := by
  have hp := hd.pos
  have hh : 2 * log d ^ 3 ≤ s / L4 d := by
    rw [le_div_iff₀ hp]
    have hu := pow_le_pow_left₀ hr.pos.le (hd.log.trans (four_lower hd)) 3
    have hl := mul_le_mul_of_nonneg_right hu hp.le
    have he := mul_le_mul_of_nonneg_right hd.four (pow_nonneg hp.le 4)
    linarith only [hl, he, (pow_le_pow_right₀ hd.one (by decide : 5 ≤ 10)).trans hs]
  have hN := Nat.lt_floor_add_one (s / L4 d)
  have he := one_le_pow₀ (n := 3) hr.growth.log_degree.le
  have hl : 12 * (2 * s * (1 / L4 d ^ 2)) ≤ s / L4 d / 2 := by
    have hu : 0 ≤ s := (pow_nonneg hp.le _).trans hs
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (small_constant hd) hu, hu]
  unfold neighborCap
  constructor <;> linarith only [overlap_log hr, hN, he, hh, hl]

end LinearArboricity.Payment

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ} {q t ε K ι : ℝ} {M G H : SimpleGraph V} {X Y S : Finset V}
    {T : I → Task V k} {r : ℕ} {v u : V} {j : I} {c : Fin k} {U : Finset (Finset V)} {a : Bool}

namespace Task

variable {T : Task V k}

noncomputable def links (T : Task V k) (a : Bool) :=
  if a then T.Q else T.R

lemma Shape.links (h : T.Shape d) (a : Bool) : T.links a ≤ T.J := by
  cases a
  · exact h.free
  · exact h.pool

lemma Shape.link_size (h : T.Shape d) (a : Bool) (v : V) :
    ((T.links a).neighborFinset v).card ≤ d :=
  (degree_le_of_le (h.links a)).trans (h.bounded _).le

end Task

noncomputable def scale (q t : ℝ) (a : Bool) := if a then t else 2*q

structure Tests (T : I → Task V k) (M : SimpleGraph V) (q t : ℝ) (d r : ℕ)
    (U : Finset (Finset V)) : Prop where
  growth : Transfer.Large r d
  matching : ∀ v, M.degree v ≤ 1
  width : ∀ Y ∈ U, Y.card = Transfer.width d
  overlap : ∀ v, (U.filter fun Y => v ∈ Y).card ≤ d ^ r
  minimum : ∀ a, L4 d ^ 10 ≤ scale q t a
  degree : ∀ i a v, ((T i).links a).degree v ≤ 2 * scale q t a

abbrev TestID (U : Finset (Finset V)) (I : Type*) (k : ℕ) :=
  ↥U ⊕ I × Fin k × Bool × V

def edge (e : V × V) := s(e.1,e.2)

namespace Job

variable (p : ∀ i, Plan (T i))

def unitHit (M : SimpleGraph V) (v : V) (_ : Job p) (e : V × V) :=
  v ∈ Transfer.mark M (edge e)

def meeting (M : SimpleGraph V) (Y : Finset V) (w : Job p) (e : V × V) :=
  ∃ v ∈ Y, unitHit p M v w e

def localHit (j : I) (c : Fin k) (a : Bool) (v : V) (w : Job p) (e : V × V) :=
  ∃ u ∈ ((T j).links a).neighborFinset v, lost p j c u w e

def hit (M : SimpleGraph V) (i : TestID U I k) (w : Job p) (e : V × V) :=
  Sum.elim (fun Y : ↥U => meeting p M Y.val w e)
    (fun z => localHit p z.1 z.2.1 z.2.2.1 z.2.2.2 w e) i

noncomputable def cap (d : ℕ) (q t K ε : ℝ) : TestID U I k → ℕ :=
  Sum.elim (fun _ => intervalCap d K ε) (fun z => neighborCap d (scale q t z.2.2.1))

end Job

lemma mark_size (hm : ∀ v, M.degree v ≤ 1) (e : V × V) :
    (Transfer.mark M (edge e)).card ≤ 4 := by
  have hh (v) : (Transfer.unit M v).card ≤ 2 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (hm v) 1)
  refine card_biUnion_le.trans ((sum_le_sum (s := (edge e).toFinset) (fun u _ => hh u)).trans ?_)
  rw [sum_const, smul_eq_mul, Sym2.card_toFinset]
  split <;> decide

end LinearArboricity.Payment
