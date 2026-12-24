import LinearArboricity.DenseForest

/-! Terminals, isolated vertices and the degree identity of v44 Lemma 5.1. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense

universe u

variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {q d : ℕ} {η : ℝ}
  {F : Fin q → SimpleGraph V} {E : Fin q → Finset V} {U A : Finset V} {x y : V}

noncomputable def terminals (H : SimpleGraph V) (U A : Finset V) : Finset V :=
  U.filter fun x => H.degree x = 1 ∨ x ∈ A

noncomputable def isolated (H : SimpleGraph V) (U : Finset V) : Finset V :=
  U.filter fun x => H.degree x = 2

def linked (H : SimpleGraph V) (x y : V) : Prop := y ≠ x ∧ H.Reachable x y

noncomputable def weight (T I : Finset V) (x : V) : ℕ :=
  (if x ∈ T then 1 else 0) + 2 * (if x ∈ I then 1 else 0)

omit [Fintype V] in
lemma indicator_sum (ha : A ⊆ U) : (∑ x ∈ U, if x ∈ A then 1 else 0 : ℕ) = A.card := by
  have he : U.filter (· ∈ A) = A := by
    ext x
    exact mem_filter.trans ⟨And.right, fun h => ⟨ha h, h⟩⟩
  rw [← sum_filter, he]
  simp

lemma weight_eq (hf : IsLinearForest H) (ha : ∀ x ∈ A, H.degree x = 0) (hx : x ∈ U) :
    weight (terminals H U A) (isolated H U) x = H.degree x + if x ∈ A then 1 else 0 := by
  by_cases h : x ∈ A
  · simp [weight, terminals, isolated, hx, h, ha x h]
  · have := hf.2 x
    simp [weight, terminals, isolated, hx, h]
    split_ifs <;> omega

lemma sum_weight (hf : IsLinearForest H) (hout : H ≤ outsideClusters G {U}) (ha : A ⊆ U)
    (hfree : ∀ x ∈ A, H.degree x = 0) :
    (terminals H U A).card + 2 * (isolated H U).card = cutSize H U + A.card := by
  have hs : ∑ x ∈ U, weight (terminals H U A) (isolated H U) x =
      ∑ x ∈ U, (H.degree x + if x ∈ A then 1 else 0) :=
    sum_congr rfl fun _ hx => weight_eq hf hfree hx
  unfold weight at hs
  have ht : terminals H U A ⊆ U := filter_subset _ _
  have hi : isolated H U ⊆ U := filter_subset _ _
  rw [sum_add_distrib, ← mul_sum, indicator_sum ht, indicator_sum hi, sum_add_distrib,
    degree_sum_eq_cutSize hout, indicator_sum ha] at hs
  exact hs

lemma EndAssignment.weight_identity (he : EndAssignment F U E)
    (hG : ClusterRequirements G U d η) (hF : Partitions (outsideClusters G {U}) F)
    (hq : 2 * q = d + 1) (hx : x ∈ U) :
    degIn G U x + ∑ i, weight (terminals (F i) U (E i)) (isolated (F i) U) x = 2 * q := by
  have hs : ∑ i, weight (terminals (F i) U (E i)) (isolated (F i) U) x =
      ∑ i, ((F i).degree x + if x ∈ E i then 1 else 0) :=
    sum_congr rfl fun i _ => weight_eq (hF.1 i) (he.free i) hx
  obtain ⟨i, hi, hu⟩ := he.unique x hx
  have heq : ∑ j, (if x ∈ E j then 1 else 0 : ℕ) = 1 := by
    rw [sum_eq_single i]
    · simp [hi]
    · exact fun j _ hne => if_neg (fun h => hne (hu j h))
    · simp
  rw [hs, sum_add_distrib, heq, ← hF.degree_eq_sum, degree_outside G hx,
    ← add_assoc, degIn_add_out G U x, (hG.2 x hx).1, hq]

lemma linked_pos (h : linked H x y) : 0 < H.degree x :=
  (H.degree_pos_iff_mem_support _).mpr (SimpleGraph.mem_support_of_reachable h.1.symm h.2)

lemma terminal_linked_degree (ha : ∀ x ∈ A, H.degree x = 0)
    (hx : x ∈ terminals H U A) (h : linked H x y) : H.degree x = 1 := by
  rcases (mem_filter.mp hx).2 with hd | he
  · exact hd
  · exact absurd (ha x he) (Nat.ne_of_gt (linked_pos h))

lemma EndAssignment.pairs (he : EndAssignment F U E) (hF : Partitions (outsideClusters G {U}) F)
    (i : Fin q) : ∃ p, PairsOn (terminals (F i) U (E i)) p ∧
      Safe (terminals (F i) U (E i)) (linked (F i)) p := by
  let T := terminals (F i) U (E i)
  have heven : T.card % 2 = 0 := by
    have hs := sum_weight (hF.1 i) (hF.2.1 i) (he.subset i) (he.free i)
    have hp := he.parity i
    unfold T
    omega
  apply pair_safely T _ heven
  · exact fun _ _ h => h.1 rfl
  · exact fun _ _ _ _ h => ⟨h.1.symm, h.2.symm⟩
  · intro x hx y hy z hz hxy hxz
    have hdx := terminal_linked_degree (he.free i) hx hxy
    have hdy := terminal_linked_degree (he.free i) hy (y := x) ⟨hxy.1.symm, hxy.2.symm⟩
    have hdz := terminal_linked_degree (he.free i) hz (y := x) ⟨hxz.1.symm, hxz.2.symm⟩
    exact (other_endpoint (hF.1 i) hdx).unique ⟨hxy.1, hxy.2, hdy⟩ ⟨hxz.1, hxz.2, hdz⟩
  · intro _
    obtain ⟨x, hx⟩ := he.nonempty i
    exact ⟨x, mem_filter.mpr ⟨he.subset i hx, .inr hx⟩,
      fun _ _ h => (Nat.ne_of_gt (linked_pos h)) (he.free i x hx)⟩

end LinearArboricity.Dense
