import LinearArboricity.WaitingLinearMean

/-! Scale, read set and failure probability for each weighted side or
neighborhood test, including its restriction to blocked vertices. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.TagTest
open Sampling LocalLemma Body Scale

variable {V J : Type*} [Fintype V] [Fintype J] {m : V → J → ℕ} {c : V → J → ℝ}
    {k b u A R s : ℝ} {g : V → ℝ} {Y : Finset V} {d : ℕ}

structure Vector (Y : Finset V) (g : V → ℝ) (s A : ℝ) : Prop where
  size : (Y.card : ℝ) ≤ 2*s
  range : ∀ v ∈ Y, |g v| ≤ A
  zero : ∀ v ∉ Y, g v = 0

noncomputable def restrict (Y : Finset V) (g : V → ℝ) (v : V) :=
  if v ∈ Y then g v else 0

omit [Fintype V] in
lemma Vector.trim (h : Vector Y g s A) (X : Finset V) :
    Vector (Y ∩ X) (restrict X g) s A := by
  refine ⟨le_trans (Nat.cast_le.mpr (card_le_card inter_subset_left)) h.size, ?_, ?_⟩
  · intro v hv
    obtain ⟨hy,hx⟩ := mem_inter.mp hv
    rw [restrict, if_pos hx]
    exact h.range v hy
  · intro v hv
    unfold restrict
    split
    · rename_i hx
      exact h.zero v fun hy => hv (mem_inter.mpr ⟨hy,hx⟩)
    · rfl

lemma Vector.energy (h : Vector Y g s A) :
    ∑ v, g v ^ 2 ≤ 2*s*A^2 := by
  have he : ∑ v, g v^2 = ∑ v ∈ Y, g v^2 := by
    symm
    exact sum_subset (subset_univ Y) fun v _ hv => by rw [h.zero v hv]; norm_num
  rw [he]
  have hh (v) (hv : v ∈ Y) : g v ^ 2 ≤ A ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.range v hv) _
  refine (sum_le_sum hh).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right h.size (sq_nonneg _)

lemma vector_expander (hd : Body.Ready d) {F : SimpleGraph V} (e : Expander F d)
    (hy : Y ⊆ verts F) (hs : (Y.card : ℝ) ≤ 2*s) :
    Vector Y (restrict Y (fun _ => 1)) s (L2 d ^ 12) ∧
    Vector Y (restrict Y (fun v => 1/share d F v)) s (L2 d ^ 12) := by
  refine ⟨⟨hs, ?_, fun v hv => if_neg hv⟩, ⟨hs, ?_, fun v hv => if_neg hv⟩⟩
  · intro v hv
    rw [restrict, if_pos hv, abs_one]
    exact one_le_pow₀ hd.one
  · intro v hv
    have hh := e.share_le hd (hy hv)
    have hp : 0 < 1 / L2 d ^ 12 := div_pos zero_lt_one (pow_pos hd.pos _)
    rw [restrict, if_pos hv, abs_of_nonneg (one_div_nonneg.mpr (hp.le.trans hh))]
    simpa using one_div_le_one_div_of_le hp hh

noncomputable def inputs (m : V → J → ℕ) (Y : Finset V) :=
  Y.biUnion fun v => univ.filter (fun j => 0 < m v j)

lemma Data.input_card (d : Data m c k b) (h : Vector Y g s A) :
    ((inputs m Y).card : ℝ) ≤ 2*s*(2*k) := by
  have hs (v) : ((univ.filter (fun j => 0 < m v j)).card : ℝ) ≤ 2*k := by
    have hh : ∑ _j ∈ univ.filter (fun j => 0 < m v j), (1 : ℝ) ≤ ∑ j, (m v j : ℝ) := by
      refine le_trans (sum_le_sum (g := fun j => (m v j : ℝ)) ?_)
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => Nat.cast_nonneg _))
      intro j hj
      change (1 : ℝ) ≤ m v j
      exact_mod_cast (show 1 ≤ m v j from (mem_filter.mp hj).2)
    simpa using hh.trans (d.rows v)
  have := d.pos
  exact Transfer.union_card (by positivity) h.size hs

lemma Data.read (d : Data m c k b) (h : Vector Y g s A) :
    Reads (fun x => ∑ v, g v * inc c k x v) (inputs m Y) := by
  intro x y he
  refine sum_congr rfl ?_
  intro v _
  by_cases hv : v ∈ Y
  · unfold inc delta
    congr 2
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : 0 < m v j
    · rw [he _ (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)]
    · have h0 := d.coeff v j
      rw [Nat.eq_zero_of_not_pos hj, Nat.cast_zero, abs_nonpos_iff] at h0
      rw [h0, zero_mul, zero_mul]
  · rw [h.zero v hv, zero_mul, zero_mul]

lemma Data.vector_tail (d : Data m c k b) (h : Vector Y g s A)
    (hs : 0 < s) (ha : 0 < A) (hr : 0 < R) (hk : 1 ≤ k) :
    mean (weight (fun _ : J => coin (1/2)))
      (fun x => if A/R*s < |∑ v, g v * inc c k x v| then 1 else 0) ≤
        2 * exp (-(s/(2*b*R^2))) := by
  have hb := d.bound
  refine (d.linear_tail (by positivity) (by positivity) h.energy).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by norm_num)
  calc
    _ = (A/R*s)^2 / (b * (2*s*A^2)) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (sq_nonneg _) hk) (by positivity)

end LinearArboricity.TagTest
