import LinearArboricity.CoverForest

/-! Initial receiver of §8.1. The blocked set is allowed to include unused
single-edge components of the sampled pool. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cover
universe u

variable {V : Type u} [Fintype V] {d : ℕ} {G M : SimpleGraph V}
  {A : Finset (Finset V)} {Z : Finset V} {T : Finset (V × V)}

structure Initial (G : SimpleGraph V) (A : Finset (Finset V)) (d : ℕ)
    (B N : SimpleGraph V) (X : Finset V) : Prop where
  sub : B ⊔ N ≤ G
  linear : IsLinearForest (B ⊔ N)
  spanning : ∀ x, 1 ≤ (B ⊔ N).degree x
  short : ∀ x y, (B ⊔ N).Adj x y → (B ⊔ N).degree x ≤ 1 ∨ (B ⊔ N).degree y ≤ 1
  separate : Disjoint B.support N.support
  matching : ∀ x, N.degree x ≤ 1
  clear : ∀ x, x ∈ N.support ↔ x ∉ X
  blocked : ∀ S ∈ given G A, ((S ∩ X).card : ℝ) ≤ (1 + S.card / (d : ℝ)) * (log d)^8

lemma initial_of_near (hd : Large d) (hreg : G.IsRegularOfDegree d) (ha : ExteriorFamily A d)
    (m : Near G M A d) : ∃ B N X, Initial G A d B N X := by
  obtain ⟨Z, p⟩ := exists_pool M m.matching hd hreg ha
  obtain ⟨T, a⟩ := attach hd hreg m p
  let X := missed M ∪ Z
  let B := join (Cycles.keep M (· ∈ Z)) T
  let N := Cycles.keep M (· ∉ Z)
  have he : B ⊔ N = join M T := by
    ext x y
    rw [SimpleGraph.sup_adj]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h.1
      · exact Or.inr h
      · exact Or.inl h.1
    · rintro (h | h)
      · by_cases hx : x ∈ Z
        · exact Or.inl (Or.inl ⟨h, hx, p.pair x y h hx⟩)
        · exact Or.inr ⟨h, hx, fun hy => hx (p.pair y x h.symm hy)⟩
      · exact Or.inl (Or.inr h)
  have hc : ∀ x, x ∈ N.support ↔ x ∉ X := by
    intro x
    constructor
    · rintro ⟨y, hy⟩ hx
      rcases mem_union.mp hx with hm | hz
      · exact mem_missed.mp hm ⟨y, hy.1⟩
      · exact hy.2.1 hz
    · intro hx
      have hh := not_or.mp (mt mem_union.mpr hx)
      obtain ⟨y, hy⟩ := not_not.mp (mt mem_missed.mpr hh.1)
      exact ⟨y, hy, hh.2, fun hz => hh.2 (p.pair y x hy.symm hz)⟩
  refine ⟨B, N, X, he.le.trans (a.sub m.sub), he.symm ▸ a.linear m.matching T (Subset.refl _),
    fun x => (a.spanning x).trans (SimpleGraph.degree_le_of_le he.ge), ?_, ?_, fun x =>
      (SimpleGraph.degree_le_of_le (Cycles.keep_le M (· ∉ Z))).trans (m.matching x), hc, ?_⟩
  · intro x y h
    exact (a.no_adj_high m.matching (he.le h)).imp
      (fun hh => (SimpleGraph.degree_le_of_le he.le).trans hh)
      (fun hh => (SimpleGraph.degree_le_of_le he.le).trans hh)
  · apply Set.disjoint_left.mpr
    rintro x ⟨y, h⟩ hn
    apply (hc x).mp hn
    rcases h with h | ⟨_, h | h⟩
    · exact mem_union_right _ h.2.1
    · exact mem_union_left _ (a.edge _ h).1
    · exact mem_union_right _ (a.edge _ h).2.2.1
  · intro S hs
    have hu : ((S ∩ X).card : ℝ) ≤ (S ∩ missed M).card + ((S ∩ Z).card : ℝ) := by
      unfold X
      rw [inter_union_distrib_left]
      exact_mod_cast card_union_le _ _
    have hl := hd.power.2
    have hpow : (log d)^4 + 2 * (log d)^6 ≤ (log d)^8 := by
      linarith only [hl.1, hl.2, (show 0 ≤ (log d)^4 by positivity)]
    linarith only [hu, m.bound S hs, p.small S hs, mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ 1 + S.card / (d : ℝ) by positivity)]

lemma Initial.coverage {B N : SimpleGraph V} {X : Finset V}
    (h : Initial G A d B N X) (hd : Large d) (ha : ExteriorFamily A d)
    (ht : 20 * (log d)^8 ≤ (d : ℝ) ^ (0.04 : ℝ)) {S : Finset V} (hs : S ∈ A) :
    9 / 10 * (S.card : ℝ) ≤ ((S.filter fun x => x ∈ N.support).card : ℝ) := by
  have hh : S.filter (fun x => x ∈ N.support) = S \ X := by ext; simp [h.clear]
  rw [hh]
  have hn := h.blocked S (mem_union_left _ hs)
  have he : ((S \ X).card : ℝ) + (S ∩ X).card = S.card := by
    exact_mod_cast card_sdiff_add_card_inter S X
  have hx := ht.trans (ha.size S hs).1
  have hd' := hd.degree
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have h2 := ht.trans ((Real.rpow_le_rpow_of_exponent_le h1 (show (0.04 : ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _))
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ S.card / (d : ℝ) by positivity)
  rw [div_mul_cancel₀ _ hd.pos.ne'] at h3
  linarith only [he, hx, hn, h3]

end LinearArboricity.Cover
