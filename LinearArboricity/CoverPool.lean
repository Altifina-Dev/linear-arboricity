import LinearArboricity.CoverSets

/-! Sparsify the eligible matching edges before choosing attachments.
This lets all missed vertices choose simultaneously using one transversal. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cover

universe u

variable {V : Type u} [Fintype V] {d : ℕ} {G M : SimpleGraph V}
  {A : Finset (Finset V)} {Z : Finset V}

lemma Large.pos (hd : Large d) : (0 : ℝ) < d := by
  have := hd.degree
  exact_mod_cast (show 0 < d by omega)

lemma Large.power (hd : Large d) :
    1000000 * (log d) ^ 2 ≤ (log d) ^ 4 ∧
    1000000 * (log d) ^ 4 ≤ (log d) ^ 6 ∧
    1000000 * (log d) ^ 6 ≤ (log d) ^ 8 := by
  have h := hd.log_bound
  have h2 : (1000000 : ℝ) ≤ (log d) ^ 2 := by nlinarith
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg (log d))],
    by linarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ (log d) ^ 4 by positivity)],
    by linarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ (log d) ^ 6 by positivity)]⟩

noncomputable def missed (M : SimpleGraph V) : Finset V := univ.filter fun v => v ∉ M.support

@[simp] lemma mem_missed {v : V} : v ∈ missed M ↔ v ∉ M.support := by simp [missed]

structure Near (G M : SimpleGraph V) (A : Finset (Finset V)) (d : ℕ) : Prop where
  sub : M ≤ G
  matching : ∀ x, M.degree x ≤ 1
  bound : ∀ S ∈ given G A, ((S ∩ missed M).card : ℝ) ≤ (1 + S.card / (d : ℝ)) * (log d)^4

lemma Near.neighbors (m : Near G M A d) (hd : Large d) (hreg : G.IsRegularOfDegree d)
    (x : V) : ((G.neighborFinset x ∩ missed M).card : ℝ) ≤ 2 * (log d)^4 := by
  have h := m.bound _ (given_neighbor G A x)
  rw [G.card_neighborFinset_eq_degree, hreg x, div_self hd.pos.ne'] at h
  linarith only [h]

structure Pool (G M : SimpleGraph V) (A : Finset (Finset V)) (d : ℕ) (Z : Finset V) : Prop where
  pair : ∀ x y, M.Adj x y → x ∈ Z → y ∈ Z
  supply : ∀ x, (log d)^6 / 2 ≤ ((G.neighborFinset x ∩ Z).card : ℝ)
  small : ∀ S ∈ given G A, ((S ∩ Z).card : ℝ) ≤ (1 + S.card / (d : ℝ)) * (log d)^6 * 2

lemma exists_pool (M : SimpleGraph V) (hm : ∀ x, M.degree x ≤ 1)
    (hd : Large d) (hreg : G.IsRegularOfDegree d) (ha : ExteriorFamily A d) :
    ∃ Z, Pool G M A d Z := by
  let p := (log d) ^ 6 / (d : ℝ)
  have hp : p ≤ 1 := (div_le_one hd.pos).mpr hd.size
  have hp' : 0 ≤ p := by unfold p; positivity
  have hg := given_tested hreg (by have := hd.degree; omega) ha
  obtain ⟨z, hz⟩ := sample_bits hd hp' hp hg (Cycles.key M) (fun _ => univ)
    (by
      intro e
      refine le_trans (card_le_card ?_) (Cycles.fiber_size M e)
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
  let Z := univ.filter fun x => z (Cycles.key M x) = true
  have he (S : Finset V) (hS : S ∈ given G A) (b : Bool) :
      good p d b S.card ((S ∩ Z).card : ℝ) := by
    have hh : S ∩ Z = S.filter fun x => z (Cycles.key M x) = true := by ext; simp [Z]
    rw [hh]
    simpa only [inter_univ] using hz S hS b
  refine ⟨Z, ?_, ?_, ?_⟩
  · intro x y he hx
    exact mem_filter.mpr ⟨mem_univ _, (Cycles.key_agree hm he) ▸ (mem_filter.mp hx).2⟩
  · intro x
    have h := he _ (given_neighbor G A x) false
    simp only [good, Bool.false_eq_true, ↓reduceIte, G.card_neighborFinset_eq_degree, hreg x,
      error] at h
    have heq : p * d = (log d) ^ 6 := div_mul_cancel₀ _ hd.pos.ne'
    rw [mul_assoc, heq] at h
    linarith only [h, hd.power.1, hd.power.2.1, sq_nonneg (log d),
      mul_le_mul_of_nonneg_right hd.slack_le.2 (show 0 ≤ (log d) ^ 6 by positivity)]
  · intro S hS
    have h := he S hS true
    simp only [good, ↓reduceIte, error] at h
    have heq : p * S.card = (S.card / (d : ℝ)) * (log d) ^ 6 := by unfold p; ring
    rw [mul_assoc, heq] at h
    have hn : 0 ≤ S.card / (d : ℝ) * (log d)^6 := by positivity
    linarith only [h, hd.power.1, hd.power.2.1, sq_nonneg (log d), hn,
      mul_le_mul_of_nonneg_right hd.slack_le.2 hn]

end LinearArboricity.Cover
