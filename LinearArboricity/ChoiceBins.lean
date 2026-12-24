import LinearArboricity.ChoicePack

/-!
# Dyadic control sets in §6.1

It suffices to control the missed choices separately at each end of a
reserved path. Splitting the paper's control sets this way gives a size
bound of twice the scale.
-/

open scoped Classical
open Finset SimpleGraph Real

namespace LinearArboricity.Cycles

universe u

variable {V : Type u} [Fintype V] {n b k : ℕ} {α κ h : ℝ} {M : SimpleGraph V}
    {L A T : Fin n → SimpleGraph V} {U : Finset V} {S : Finset (Fin n)}

noncomputable def controls (L T : Fin n → SimpleGraph V) (x : V) (i : ℕ) :
    Finset (Fin n) :=
  univ.filter fun j ↦ 0 < (T j).degree x ∧ 2^i ≤ (L j).edgeFinset.card ∧
    (L j).edgeFinset.card < 2 * 2^i

theorem mem_controls {i : ℕ} {j : Fin n} {x : V} :
    j ∈ controls L T x i ↔ 0 < (T j).degree x ∧ 2^i ≤ (L j).edgeFinset.card ∧
    (L j).edgeFinset.card < 2 * 2^i := by simp [controls]

private theorem dyadic {m : ℕ} (hm : 0 < m) (hk : m < 2^k) :
    ∃ i : Fin k, 2^i.val ≤ m ∧ m < 2 * 2^i.val := by
  induction k with
  | zero => simp at hk; omega
  | succ k ih =>
    by_cases h : m < 2^k
    · obtain ⟨i, hi⟩ := ih h
      exact ⟨i.castSucc, hi⟩
    · rw [pow_succ'] at hk
      exact ⟨Fin.last k, le_of_not_gt h, hk⟩

theorem Lists.controls_card (l : Lists M L b α) (hα : 0 < α) (ht : ∀ j, T j ≤ L j)
    (x : V) (i : ℕ) :
    ((controls L T x i).card : ℝ) ≤ 2 * 2^i := by
  let C := controls L T x i
  calc
    _ = ∑ _j ∈ C, (1 : ℝ) := by simp [C]
    _ ≤ ∑ j ∈ C, (2 * 2^i) * ((L j).degree x / ((L j).edgeFinset.card : ℝ)) := by
      refine sum_le_sum fun j hj ↦ ?_
      obtain ⟨hd, hlo, hhi⟩ := mem_controls.mp hj
      have hd' : (1 : ℝ) ≤ (L j).degree x := by
        exact_mod_cast (show 1 ≤ (L j).degree x from hd.trans_le (degree_le_of_le (ht j)))
      have hm : (0 : ℝ) < (L j).edgeFinset.card := by
        exact_mod_cast (show 0 < 2^i from by positivity).trans_le hlo
      have hh : ((L j).edgeFinset.card : ℝ) < 2 * 2^i := by exact_mod_cast hhi
      rw [← mul_div_assoc, le_div_iff₀ hm, one_mul]
      exact hh.le.trans (le_mul_of_one_le_right (by positivity) hd')
    _ ≤ ∑ j, (2 * 2^i) * ((L j).degree x / ((L j).edgeFinset.card : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by positivity
    _ = (2 * 2^i) * load L x := by rw [← mul_sum, load]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((l.budget x).trans (sub_le_self _ hα.le))

theorem ListReserve.spare_load (r : ListReserve M L A T U α κ) (l : Lists M L b α)
    (hh : 0 < h) (hk : b^2 < 2^k) (hp : 0 < κ)
    (hs : ∀ x, ∀ i : Fin k,
      ((S ∩ controls L T x i.val).card : ℝ) ≤ 2 * 2^i.val / h) (x : V) :
    ∑ j ∈ S, ((T j).degree x : ℝ) / (T j).edgeFinset.card ≤ k * (4 / (κ * h)) := by
  let w (j : Fin n) : ℝ := ((T j).degree x : ℝ) / (T j).edgeFinset.card
  let C (i : Fin k) := controls L T x i.val
  have hw (j) : 0 ≤ w j := by unfold w; positivity
  have hbin (i : Fin k) (j) (hj : j ∈ C i) : w j ≤ 2 / (κ * 2^i.val) := by
    have hm : (2 : ℝ)^i.val ≤ (L j).edgeFinset.card := by
      exact_mod_cast (mem_controls.mp hj).2.1
    have ht := (mul_le_mul_of_nonneg_left hm hp.le).trans (r.saved j)
    have hd : ((T j).degree x : ℝ) ≤ 2 := by
      exact_mod_cast (degree_le_of_le (r.spare j)).trans (l.atMostTwo j x)
    exact div_le_div₀ (by norm_num) hd (by positivity) ht
  calc
    _ ≤ ∑ j ∈ S, ∑ i, if j ∈ C i then w j else 0 := by
      refine sum_le_sum fun j _ ↦ ?_
      by_cases hj : 0 < (T j).degree x
      · have ht := hj.trans_le (degree_le_of_le (r.spare j))
        have hm : 0 < (L j).edgeFinset.card := by
          have hd := (L j).sum_degrees_eq_twice_card_edges
          have hx := single_le_sum (f := fun z ↦ (L j).degree z) (fun _ _ ↦ Nat.zero_le _) (mem_univ x)
          dsimp only at hx
          rw [hd] at hx
          omega
        obtain ⟨i, hi⟩ := dyadic hm ((l.upper j).trans_lt hk)
        have hc : j ∈ C i := mem_controls.mpr ⟨hj, hi⟩
        have hb := single_le_sum (f := fun r ↦ if j ∈ C r then w j else 0)
          (fun _ _ ↦ by dsimp only; split <;> first | exact hw _ | exact le_rfl) (mem_univ i)
        simp only [if_pos hc] at hb
        exact hb
      · have hz : (T j).degree x = 0 := by omega
        simp [w, hz]
    _ = ∑ i, ∑ j ∈ S ∩ C i, w j := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ ↦ by rw [← sum_filter, filter_mem_eq_inter]
    _ ≤ ∑ _i : Fin k, 4 / (κ * h) := by
      refine sum_le_sum fun i _ ↦ ?_
      calc
        _ ≤ ∑ _j ∈ S ∩ C i, 2 / (κ * 2^i.val) :=
          sum_le_sum fun j hj ↦ hbin i j (mem_inter.mp hj).2
        _ = ((S ∩ C i).card : ℝ) * (2 / (κ * 2^i.val)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 2 * 2^i.val / h * (2 / (κ * 2^i.val)) :=
          mul_le_mul_of_nonneg_right (hs x i) (by positivity)
        _ = _ := by field_simp; ring
    _ = _ := by simp

end LinearArboricity.Cycles
