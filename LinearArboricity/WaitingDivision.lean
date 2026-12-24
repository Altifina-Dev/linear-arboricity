import LinearArboricity.WaitingScore

/-! The two prescribed parts at a vertex and their score. A positive
pair gives a tag with an opposite position which is neither returning
nor a tag of the specified family. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal

variable {E : Type*} {k : ℕ} {U T R A : Finset E}

structure Division (U T R A : Finset E) (k : ℕ) : Prop where
  subset : A ⊆ U
  size : A.card = k
  returns : R ⊆ A
  count : (T ∩ A).card = min T.card (k-R.card)

lemma divide (hu : U.card = 2*k) (ht : T ⊆ U) (hr : R ⊆ U)
    (hd : Disjoint T R) (hk : R.card ≤ k) :
    ∃ A, Division U T R A k := by
  have he := card_union_of_disjoint hd
  by_cases h : T.card + R.card ≤ k
  · obtain ⟨A,h1,h2,h3⟩ := exists_subsuperset_card_eq
      (union_subset ht hr) (show (T ∪ R).card ≤ k by omega)
      (show k ≤ U.card by omega)
    refine ⟨A,h2,h3,subset_union_right.trans h1,?_⟩
    rw [inter_eq_left.mpr (subset_union_left.trans h1), min_eq_left (by omega)]
  · obtain ⟨P,hp,he⟩ := exists_subset_card_eq (s := T)
      (show k-R.card ≤ T.card by omega)
    have hh := hd.mono_left hp
    refine ⟨P ∪ R, union_subset (hp.trans ht) hr, ?_, subset_union_right, ?_⟩
    · rw [card_union_of_disjoint hh, he]
      omega
    · rw [inter_union_distrib_left, inter_eq_right.mpr hp,
        disjoint_iff_inter_eq_empty.mp hd, union_empty, he, min_eq_right (by omega)]

noncomputable def points (T A : Finset E) (x : E) : ℤ :=
  if x ∈ T then (if x ∈ A then 1 else -1) else 0

lemma Division.exit (h : Division U T R A k) {x y : E} (hx : x ∈ A)
    (hy : y ∈ U \ A) (hp : 0 < points T A x + points T A y) :
    x ∈ T ∧ y ∉ T ∧ y ∉ R := by
  obtain ⟨_, hy⟩ := mem_sdiff.mp hy
  simp only [points, if_pos hx, if_neg hy] at hp
  refine ⟨?_, ?_, fun h' => hy (h.returns h')⟩
  · by_contra hn
    rw [if_neg hn] at hp
    split at hp <;> omega
  · intro hn
    rw [if_pos hn] at hp
    split at hp <;> omega

lemma Division.total (h : Division U T R A k) (ht : T ⊆ U) :
    (∑ e ∈ U, points T A e).toNat = score k T.card R.card := by
  have hs : ∑ e ∈ U, points T A e = ∑ e ∈ T, points T A e :=
    (sum_subset ht fun e _ he => by simp [points,he]).symm
  have he (e) (he : e ∈ T) :
      points T A e = (if e ∈ A then (2 : ℤ) else 0) - 1 := by
    unfold points
    rw [if_pos he]
    split <;> norm_num
  have hf : T.filter (fun e => e ∈ A) = T ∩ A := by ext; simp
  rw [hs, sum_congr rfl he, sum_sub_distrib, ← sum_filter, hf, sum_const,
    sum_const, nsmul_eq_mul, nsmul_eq_mul, h.count]
  unfold score
  omega

end LinearArboricity.Terminal
