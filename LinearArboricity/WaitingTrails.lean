import LinearArboricity.WaitingParity

/-! Uniform tests that break the prescribed long trails at cost two. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Transfer
open Protect

variable {V I J : Type*} [Fintype V] [Fintype I] [Fintype J]
    {d K : ℕ} {G M H : SimpleGraph V} {P : Finset (Sym2 V)}
    {A : I → Finset ↥P} {μ : J → V → ℝ} {R : J → ℝ} {X : Finset V}

lemma power_limit (h : Large K d) {n : ℕ} (hn : n ≤ 12*(K+r0)) :
    (d : ℝ)^n ≤ limit d := by
  let z := log (log d)
  have he := h.growth.log_log
  unfold Scale.base at he
  have hh : (324 : ℝ) ≤ z := by
    have hu : (324 : ℝ) ≤ K+r0 := by
      exact_mod_cast (show 324 ≤ K+r0 by unfold r0; omega)
    rw [Nat.cast_add] at he
    unfold z
    linarith only [hu, he]
  have hp : 0 < z := by linarith only [hh]
  have hm : z ^ 3 / 27 ≤ log d := by
    have ht := pow_le_pow_left₀ (by positivity : 0 ≤ z/3)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (z/3))) 3
    rw [← Real.exp_nat_mul, show (↑(3 : ℕ) : ℝ)*(z/3) = z by norm_num; ring] at ht
    have heq : exp z = log d := Real.exp_log h.pos
    linarith only [ht, heq]
  have hn' : (n : ℝ) ≤ 12*z := by
    have h' : (n : ℝ) ≤ 12 * ((K+r0 : ℕ) : ℝ) := by exact_mod_cast hn
    unfold z
    linarith only [h', he]
  have hu : (n : ℝ)*z ≤ 3*log d := by
    linarith only [hm, mul_le_mul_of_nonneg_right hn' hp.le,
      mul_le_mul_of_nonneg_right hh (sq_nonneg z), sq_nonneg z]
  rw [limit, ← Real.log_le_iff_le_exp (pow_pos h.cover.pos n), Real.log_pow, le_div_iff₀ hp]
  change n * log d * z ≤ _
  linarith only [mul_le_mul_of_nonneg_right hu h.pos.le]

noncomputable def trailTest (A : Finset ↥P) (e : ↥P) : ℝ :=
  if e ∈ A then 1 / A.card else 0

structure Trails (A : I → Finset ↥P) (K d : ℕ) : Prop where
  long : ∀ i, scale d ^ 12 / 20 ≤ (A i).card
  upper : ∀ i, ((A i).card : ℝ) ≤ scale d ^ 12
  overlap : ∀ e, (univ.filter fun i => e ∈ A i).card ≤ d^K

omit [Fintype V] in
lemma positive_test {A : Finset ↥P} {e : ↥P} (h : 0 < trailTest A e) : e ∈ A := by
  by_contra hn
  simp [trailTest,hn] at h

omit [Fintype V] in
lemma Trails.tests (t : Trails A K d) (hd : Large K d) :
    Tests P (fun i => trailTest (A i)) d := by
  have hp : 0 < scale d := hd.cover.pos.trans_le hd.d_le
  have hu : scale d ^ 10 ≤ scale d ^ 12 / 20 := by
    have hh : 20 ≤ scale d := le_trans
      (show (20 : ℝ) ≤ d by exact_mod_cast (show 20 ≤ d from le_trans (by decide) hd.cover.degree))
      hd.d_le
    rw [le_div_iff₀ (by norm_num), show 12 = 10 + 2 by rfl, pow_add]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hh]) (by positivity)
  have hl (i) := hu.trans (t.long i)
  have hs : scale d ^ 12 ≤ limit d := by
    rw [scale, ← pow_mul]
    exact power_limit hd (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hi := (pow_pos hp _).trans_le (hl i)
    have he : ∑ e, trailTest (A i) e = 1 := by
      unfold trailTest
      rw [← sum_filter, sum_const, nsmul_eq_mul,
        show (univ.filter fun e => e ∈ A i) = A i by ext; simp]
      exact mul_div_cancel₀ _ hi.ne'
    refine ⟨?_, ?_, le_trans (by norm_num : (1 : ℝ)/10 ≤ 1) he.ge, he.le⟩
    · intro e
      unfold trailTest
      split <;> positivity
    · intro e
      unfold trailTest
      split
      · exact one_div_le_one_div_of_le (pow_pos hp _) (hl i)
      · positivity
  · intro i
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) ((t.upper i).trans hs)
    exact fun e he => positive_test (mem_filter.mp he).2
  · intro e
    have h1 := (Nat.cast_le (α := ℝ)).mpr (t.overlap e)
    rw [Nat.cast_pow] at h1
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
      (h1.trans (power_limit hd (by omega)))
    exact fun i hi => mem_filter.mpr ⟨mem_univ _, positive_test (mem_filter.mp hi).2⟩

theorem break_trails (hd : Large K d) (r : Receiver G H M X)
    (h : Eligible G M P d) (t : Trails A K d) (hm : Measures μ R K d) :
    ∃ B, Receiver G (enlarge H M B) (remain M B) (X ∪ blocked M B) ∧
      Disjoint X (blocked M B) ∧ (∀ j, ∑ v ∈ blocked M B, μ j v ≤ 2/log d^3 * R j) ∧
      (∀ i, ∃ e ∈ B, e ∈ A i) ∧
      (∀ v, (moved B).degree v ≤ 1) ∧ (∀ v, degIn G (blocked M B) v ≤ 4) := by
  obtain ⟨T, B, _, a, hb, hh, hl, hu⟩ := exists_transfer hd r h (t.tests hd) hm
  refine ⟨B,hb,hh,hl,?_,a.moved_degree h,a.neighbors h (le_sup_right.trans r.sub) le_rfl⟩
  intro i
  obtain ⟨e,he,hp⟩ := hu i
  exact ⟨e,he,positive_test hp⟩

end LinearArboricity.Transfer
