import LinearArboricity.CutTransferLabels

/-!
For a token, the sum of the weights over triples containing that token
can be computed over the eligible neighbors of its site. Only the mate
of the given token is excluded.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Nibble Sampling LocalLemma Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {V : Type u} [Fintype V] {I C Y : Type*} [Fintype Y]
    {M : SimpleGraph V} {R : I → C → Y → Finset V} {i : I} {u : Y} {c : C} {x : V}
    {Q : I → SimpleGraph Y} {n : ℕ} {a : Fin n → I} {l r : Fin n → Y}

omit [Fintype Y] in
lemma Sites.membership (b : Sites M R) (hx : x ∈ R i c u) {j : Fin n}
    (hj : 0 < (candidate M R a l r j).degree x) :
    j ∈ incident a l r i u := by
  rw [← card_neighborFinset_eq_degree] at hj
  obtain ⟨y,hy⟩ := card_pos.mp hj
  have he := (mem_neighborFinset _ _ _).mp hy
  rcases he.2.2 with ⟨d,h,_⟩ | ⟨d,_,h⟩
  · have hh := b.unique _ _ _ _ _ _ _ h hx
    exact mem_filter.mpr ⟨mem_univ _,hh.1,Or.inl hh.2.2⟩
  · have hh := b.unique _ _ _ _ _ _ _ h hx
    exact mem_filter.mpr ⟨mem_univ _,hh.1,Or.inr hh.2.2⟩

omit [Fintype V] [Fintype Y] in
lemma used {y : V} {j : Fin n} (he : (candidate M R a l r j).Adj x y) :
    ∃ i c u, x ∈ R i c u := by
  rcases he.2.2 with ⟨d,h,_⟩ | ⟨d,_,h⟩ <;> exact ⟨_,_,_,h⟩

omit [Fintype Y] in
lemma not_used (M : SimpleGraph V) (a : Fin n → I) (l r : Fin n → Y)
    (hx : ¬∃ i c u, x ∈ R i c u) :
    star (candidate M R a l r) (Sum.inr x) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr ?_
  rintro ⟨j,e⟩ he
  induction e using Sym2.inductionOn with
  | _ y z =>
    obtain ⟨hv,hw⟩ := mem_filter.mp he
    have hh : (candidate M R a l r j).Adj y z := mem_triples.mp hv
    rcases Sym2.mem_iff.mp (path_mem.mp hw) with rfl | rfl
    · exact hx (used hh)
    · exact hx (used hh.symm)

noncomputable def weights (L : ℝ) (p : I → Y → ℝ)
    (a : Fin n → I) (l r : Fin n → Y) (j : Fin n) :=
  1 / (L * p (a j) (l j) * p (a j) (r j))

omit [Fintype Y] in
lemma weights_at (L : ℝ) (p : I → Y → ℝ) {j : Fin n} (hj : j ∈ incident a l r i u) :
    weights L p a l r j = 1/(L*p i u) * (1/p i (opposite l r u j)) := by
  obtain ⟨h₁,h₂⟩ := at_end hj
  unfold weights
  rw [h₁,div_mul_div_comm,one_mul]
  rcases Sym2.eq_iff.mp h₂ with hh | hh
  · rw [hh.1,hh.2]
  · rw [hh.1,hh.2,mul_right_comm]

lemma Sites.path_sum (b : Sites M R) (h : Lists Q a l r) (hx : x ∈ R i c u)
    (L : ℝ) (p : I → Y → ℝ) :
    ∑ e ∈ star (candidate M R a l r) (Sum.inr x), weights L p a l r e.1 =
      1/(L*p i u) * ∑ v ∈ (Q i).neighborFinset u,
        (1/p i v) * (R i c v \ M.neighborFinset x).card := by
  rw [path_weight,← sum_subset (subset_univ (incident a l r i u)) (f := fun j ↦
    weights L p a l r j * (candidate M R a l r j).degree x) (by
      intro j _ hj
      dsimp only
      rw [Nat.eq_zero_of_not_pos (fun ht ↦ hj (b.membership hx ht)),Nat.cast_zero,mul_zero]),
    ← h.image,sum_image (h.inj _ _),mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have he : u ≠ opposite l r u j := by
    have hv := mem_image_of_mem (opposite l r u) hj
    rw [h.image,mem_neighborFinset] at hv
    exact hv.ne
  rw [weights_at _ _ hj,indexed hj,← card_neighborFinset_eq_degree,b.neighbors he hx,mul_assoc]

lemma Sites.star_size (b : Sites M R) (h : Lists Q a l r) (hx : x ∈ R i c u) :
    (star (candidate M R a l r) (Sum.inr x)).card ≤ 2 * (Q i).degree u := by
  have he := b.path_sum h hx 1 (fun _ _ ↦ 1)
  simp only [weights,one_mul,div_one,sum_const,nsmul_eq_mul,mul_one] at he
  have hh (v) : ((R i c v \ M.neighborFinset x).card : ℝ) ≤ 2 := by
    exact_mod_cast (card_le_card sdiff_subset).trans (b.bound i c v)
  have hc := he.le.trans (sum_le_sum fun v _ ↦ hh v)
  rw [sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree,mul_comm] at hc
  exact_mod_cast hc

omit [Fintype Y] in
lemma Sites.mate_total (b : Sites M R) (i : I) (c : C) (x : V) (S : Finset Y) :
    ∑ v ∈ S, (R i c v ∩ M.neighborFinset x).card ≤ 1 := by
  have hd : (S : Set Y).PairwiseDisjoint (fun v ↦ R i c v ∩ M.neighborFinset x) := by
    intro u _ v _ h
    exact disjoint_left.mpr fun _ hu hv ↦
      h (b.unique _ _ _ _ _ _ _ (mem_inter.mp hu).1 (mem_inter.mp hv).1).2.2
  rw [← card_biUnion hd]
  refine le_trans (card_le_card ?_) ((card_neighborFinset_eq_degree M x).le.trans (b.mate x))
  intro y hy
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp hy
  exact (mem_inter.mp hv).2

end LinearArboricity.Cycles.StageRanks
