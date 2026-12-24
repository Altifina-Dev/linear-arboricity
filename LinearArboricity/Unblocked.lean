import LinearArboricity.CoverInitial
import LinearArboricity.ReservationGraph

/-! The matching in the final receiver (§12). The construction may add
edges on blocked units. Only unblocked units have to remain unchanged. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles

universe u

variable {V : Type u} [Fintype V] {G B N R : SimpleGraph V} {d : ℕ}
    {X Z : Finset V} {A : Finset (Finset V)}

structure Preserved (B N R : SimpleGraph V) (X Z : Finset V)
    (A : Finset (Finset V)) : Prop where
  grows : X ⊆ Z
  units : ∀ x y, N.Adj x y → x ∉ Z → y ∉ Z
  unchanged : ∀ x y, x ∉ Z → (R.Adj x y ↔ (B ⊔ N).Adj x y)
  later : ∀ S ∈ A, ((S ∩ (Z \ X)).card : ℝ) ≤ S.card / (20 : ℝ)

def freeEdges (R : SimpleGraph V) (Z : Finset V) := keep R (· ∉ Z)

theorem Preserved.adj (a : Preserved B N R X Z A) (h : Cover.Initial G A d B N X)
    {x y : V} (hx : x ∉ Z) : R.Adj x y ↔ N.Adj x y := by
  rw [a.unchanged x y hx, sup_adj]
  exact or_iff_right (fun e => Set.disjoint_left.mp h.separate ⟨y,e⟩
    ((h.clear x).mpr (fun hz => hx (a.grows hz))))

theorem Preserved.split (a : Preserved B N R X Z A) (h : Cover.Initial G A d B N X) :
    R = keep R (· ∈ Z) ⊔ freeEdges R Z := by
  ext x y
  rw [sup_adj]
  constructor
  · intro e
    by_cases hx : x ∈ Z
    · exact Or.inl ⟨e, hx, by
        by_contra hy
        exact a.units y x ((a.adj h hy).mp e.symm) hy hx⟩
    · exact Or.inr ⟨e, hx, a.units x y ((a.adj h hx).mp e) hx⟩
  · exact fun he => he.elim (fun h => h.1) (fun h => h.1)

theorem Preserved.matching (a : Preserved B N R X Z A) (h : Cover.Initial G A d B N X)
    (x : V) : (freeEdges R Z).degree x ≤ 1 := by
  have hs : freeEdges R Z ≤ N := fun _ _ e => (a.adj h e.2.1).mp e.1
  exact (degree_le_of_le hs).trans (h.matching x)

theorem Preserved.free (a : Preserved B N R X Z A) (h : Cover.Initial G A d B N X)
    {x : V} : x ∈ (freeEdges R Z).support ↔ x ∉ Z := by
  constructor
  · rintro ⟨y,e⟩
    exact e.2.1
  · intro hx
    obtain ⟨y,hy⟩ := (h.clear x).mpr (fun hz => hx (a.grows hz))
    exact ⟨y,(a.adj h hx).mpr hy,hx,a.units x y hy hx⟩

omit [Fintype V] in
theorem free_separate (R : SimpleGraph V) (Z : Finset V) :
    Disjoint (keep R (· ∈ Z)).support (freeEdges R Z).support := by
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨y,e⟩ ⟨z,f⟩
  exact f.2.1 e.2.1

theorem Preserved.coverage (a : Preserved B N R X Z A) (h : Cover.Initial G A d B N X)
    (hd : (1 : ℝ) ≤ d) (ha : ExteriorFamily A d)
    (ht : 40 * (log d)^8 ≤ (d : ℝ) ^ (0.04 : ℝ)) {S : Finset V} (hs : S ∈ A) :
    9 / 10 * (S.card : ℝ) ≤ ((S.filter fun x => x ∈ (freeEdges R Z).support).card : ℝ) := by
  have hh : S.filter (fun x => x ∈ (freeEdges R Z).support) = S \ Z := by
    ext
    simp [a.free h]
  rw [hh]
  have hu : ((S ∩ Z).card : ℝ) ≤ (S ∩ X).card + ((S ∩ (Z \ X)).card : ℝ) := by
    have hu : S ∩ Z ⊆ S ∩ X ∪ S ∩ (Z \ X) := by
      intro x hx
      simp only [mem_union, mem_sdiff, mem_inter] at *
      tauto
    exact_mod_cast (card_le_card hu).trans (card_union_le _ _)
  have he : ((S \ Z).card : ℝ) + (S ∩ Z).card = S.card := by
    exact_mod_cast card_sdiff_add_card_inter S Z
  have h2 := ht.trans ((Real.rpow_le_rpow_of_exponent_le hd
    (show (0.04 : ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _))
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ S.card / (d : ℝ) by positivity)
  rw [div_mul_cancel₀ _ (by linarith : (d : ℝ) ≠ 0)] at h3
  linarith only [hu, he, h3, a.later S hs, h.blocked S (mem_union_left _ hs),
    ht.trans (ha.size S hs).1]

end LinearArboricity.Cycles
