import LinearArboricity.CutTestTagFailure

/-!
Independent choices at the ends of the paths. Each input bit can affect both
ends of one path. For a singleton input it can also mark one token as a port.
-/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut.Draw

open Sampling TagTest LocalLemma

variable {V U J : Type*} [Fintype V] [Fintype U] [Fintype J]
    {T : V → Finset U} {key : U → J} {pick : (J → Bool) → U → Bool} {p μ : ℝ}

noncomputable def mark (T : V → Finset U) (f : U → Bool) (v : V) : ℝ :=
  ((T v).filter fun u ↦ f u).card

noncomputable def centered (T : V → Finset U) (μ : ℝ) (f : U → Bool) (v : V) : ℝ :=
  mark T f v - μ * (T v).card

noncomputable def mult (T : V → Finset U) (key : U → J) (v : V) (j : J) : ℕ :=
  ((T v).filter fun u ↦ key u = j).card

structure Scheme (T : V → Finset U) (key : U → J) (pick : (J → Bool) → U → Bool)
    (p μ : ℝ) : Prop where
  rows : ∀ v, (T v).card ≤ 2
  separate : ∀ v w u, u ∈ T v → u ∈ T w → v = w
  pairs : ∀ j, (univ.filter fun u ↦ key u = j).card ≤ 2
  reads : ∀ u (x y : J → Bool), x (key u) = y (key u) → pick x u = pick y u
  average : ∀ u, mean (weight (fun _ : J ↦ coin p)) (fun x ↦ if pick x u then 1 else 0) = μ
  lo : 0 ≤ p
  hi : p ≤ 1

omit [Fintype V] [Fintype U] in
lemma mark_sum (T : V → Finset U) (f : U → Bool) (v : V) :
    mark T f v = ∑ u ∈ T v, if f u then (1:ℝ) else 0 := by
  rw [← sum_filter]
  simp [mark]

omit [Fintype V] in
lemma Scheme.mean_zero (a : Scheme T key pick p μ) (v : V) :
    mean (weight (fun _ : J ↦ coin p)) (fun x ↦ centered T μ (pick x) v) = 0 := by
  simp only [centered,mark_sum]
  rw [mean_sub,mean_const (weight_sum (fun _ ↦ coin_sum p)),mean_sum]
  simp only [a.average,sum_const,nsmul_eq_mul,mul_comm,sub_self]

lemma Scheme.data (a : Scheme T key pick p μ) : Data (mult T key) (fun _ _ ↦ 0) 1 2 := by
  refine ⟨by norm_num,by norm_num,fun _ _ ↦ by simp,?_,?_⟩
  · intro v
    have he : ∑ j, mult T key v j = (T v).card := by
      simpa only [mult] using (card_eq_sum_card_fiberwise
        (s := T v) (t := univ) (f := key) (fun _ _ ↦ mem_univ _)).symm
    rw [← Nat.cast_sum,he,mul_one]
    exact_mod_cast a.rows v
  · intro j
    let P (v) := (T v).filter fun u ↦ key u = j
    have hs : univ.biUnion P ⊆ univ.filter (fun u ↦ key u = j) := by
      intro u hu
      obtain ⟨v,_,hv⟩ := mem_biUnion.mp hu
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
    have hd : (univ : Finset V).toSet.PairwiseDisjoint P := by
      intro v _ w _ h
      exact disjoint_left.mpr fun u hu hw ↦ h (a.separate _ _ _
        (mem_filter.mp hu).1 (mem_filter.mp hw).1)
    have hh := (card_le_card hs).trans (a.pairs j)
    rw [card_biUnion hd] at hh
    exact_mod_cast hh

omit [Fintype V] in
lemma Scheme.change (a : Scheme T key pick p μ) (v : V) {j : J} {x y : J → Bool}
    (h : ∀ i, i ≠ j → x i = y i) :
    |centered T μ (pick x) v - centered T μ (pick y) v| ≤ mult T key v j := by
  unfold centered mult
  simp only [sub_sub_sub_cancel_right,mark_sum,← sum_sub_distrib]
  have h₁ : ((((T v).filter fun u ↦ key u = j).card : ℕ) : ℝ) =
      ∑ u ∈ T v, if key u = j then (1:ℝ) else 0 := by rw [← sum_filter]; simp
  rw [h₁]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ ↦ ?_)
  by_cases hu : key u = j
  · cases h₁ : pick x u <;> cases h₂ : pick y u <;> norm_num [hu]
  · simp [hu,a.reads u x y (h _ hu)]

lemma Scheme.linear (a : Scheme T key pick p μ) (g : V → ℝ) :
    ∃ c : J → ℝ, Changes (fun x ↦ ∑ v, g v * centered T μ (pick x) v) univ c ∧
      ∑ j, c j ^ 2 ≤ 4 * ∑ v, g v ^ 2 := by
  refine ⟨_,?_,by simpa only [show (2:ℝ)*2/1 = 4 by norm_num] using a.data.variance g⟩
  intro j _ x y h
  rw [← sum_sub_distrib,influence,div_one]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ ↦ ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (a.change _ h) (abs_nonneg _)

end LinearArboricity.Cut.Draw
