import LinearArboricity.PaymentWatch

/-! The matching in the receiver stays available on the unblocked
vertices. We also retain the exterior sets needed in §12. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k r i t : ℕ} {w K D : ℝ}
    {M G J H : SimpleGraph V} {X Y S : Finset V} {U : Finset (Finset V)}
    {A : Type*} [Fintype A] {μ : A → V → ℝ} {N : A → ℝ}
    {P : Finset (SimpleGraph V)} {F B : I → SimpleGraph V} {c : I → ℕ}
    {L M₀ : SimpleGraph V} {Z : Finset V}
open Protect

lemma unchanged (a : Transfer.Receiver G H M Y) (old : L ⊔ M₀ ≤ H ⊔ M)
    (hi : Cover.Initial G U d L M₀ Z) (hg : Z ⊆ Y) (x y : V) (hx : x ∉ Y) :
    (H ⊔ M).Adj x y ↔ (L ⊔ M₀).Adj x y := by
  refine ⟨?_,fun h => old h⟩
  intro he
  have ha : M.Adj x y := Or.resolve_left he fun hh =>
    Set.disjoint_left.mp a.separate ⟨y,hh⟩ ((a.clear x).mpr hx)
  obtain ⟨z,hz⟩ := (hi.clear x).mpr fun h => hx (hg h)
  have hz' : M.Adj x z := Or.resolve_left (old (Or.inr hz)) fun hh =>
    Set.disjoint_left.mp a.separate ⟨z,hh⟩ ((a.clear x).mpr hx)
  have hh : (M.neighborFinset x).card ≤ 1 := a.matching x
  have hy : y = z := card_le_one_iff.mp hh ((mem_neighborFinset _ _ _).mpr ha)
    ((mem_neighborFinset _ _ _).mpr hz')
  exact Or.inr (hy ▸ hz)

lemma preserved (a : Transfer.Receiver G H M Y) (old : L ⊔ M₀ ≤ H ⊔ M)
    (hi : Cover.Initial G U d L M₀ Z) (hg : Z ⊆ Y)
    (hs : ∀ S ∈ U, ((S ∩ (Y \ Z)).card:ℝ) ≤ S.card / (20:ℝ)) :
    Cycles.Preserved L M₀ (H ⊔ M) Z Y U := by
  refine ⟨hg,?_,fun _ _ => unchanged a old hi hg _ _,hs⟩
  intro x y he hx
  have hh : M.Adj x y := Or.resolve_left (old (Or.inr he)) fun hh =>
    Set.disjoint_left.mp a.separate ⟨y,hh⟩ ((a.clear x).mpr hx)
  exact (a.clear y).mp ⟨x,hh.symm⟩

lemma transfer_mono {P : Finset (Sym2 V)} {E : Finset ↥P}
    (h : Transfer.Eligible G M P d) (H : SimpleGraph V) :
    H ⊔ M ≤ Transfer.enlarge H M E ⊔ Transfer.remain M E := by
  rw [h.expand]
  exact sup_le (le_sup_left.trans le_sup_right) le_sup_left

omit [Fintype A] in
lemma Paid.mono {q b ε ι : ℝ} {T : I → Task V k} {p : ∀ j, Plan (T j)}
    {x : Job p → V × V} (a : Paid T d r q b ε K ι G H M X μ N U p x) :
    H ⊔ M ≤ Job.enlarged H M x ⊔ Job.spare M x := by
  rw [a.formula]
  exact le_sup_left

namespace History

variable (h : History d w K (watch U P F B) (allowance U P B d c) X Y i t)
    (b : Limits d w K D i t)
include h b
omit [Fintype I]

lemma exterior (hd : Transfer.Large r d)
    (hc : ∀ S ∈ U, ((S ∩ (X \ Z)).card:ℝ) ≤ 8 / log d ^ 2 * S.card) :
    ∀ S ∈ U, ((S ∩ (Y \ Z)).card:ℝ) ≤ S.card / (20:ℝ) := by
  intro S hs
  have ht := h.total b (Sum.inl (Sum.inl ⟨S,hs⟩)) (Nat.cast_nonneg _)
  change ∑ x ∈ Y \ X, indicator S x ≤ iota w / 4 * S.card at ht
  rw [indicator_sum] at ht
  have he : S ∩ (Y \ Z) ⊆ (S ∩ (X \ Z)) ∪ (S ∩ (Y \ X)) := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    obtain ⟨hy,hz⟩ := mem_sdiff.mp hy
    by_cases h' : x ∈ X
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨h',hz⟩⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨hy,h'⟩⟩)
  have hh : 8 / log d ^ 2 ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (pow_pos hd.pos _) (by norm_num)]
    nlinarith only [hd.log]
  have hl := (hc S hs).trans (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
  have hu := mul_le_mul_of_nonneg_right b.scales.iota_bound (Nat.cast_nonneg S.card)
  refine (Nat.cast_le.mpr ((card_le_card he).trans (card_union_le _ _))).trans ?_
  rw [Nat.cast_add]
  linarith only [ht,hl,hu,Nat.cast_nonneg (α := ℝ) S.card]

theorem preserves (hd : Transfer.Large r d)
    (a : Transfer.Receiver G H M Y) (old : L ⊔ M₀ ≤ H ⊔ M)
    (hi : Cover.Initial G U d L M₀ Z) (hg : Z ⊆ X)
    (hc : ∀ S ∈ U, ((S ∩ (X \ Z)).card:ℝ) ≤ 8 / log d ^ 2 * S.card) :
    Cycles.Preserved L M₀ (H ⊔ M) Z Y U :=
  preserved a old hi (hg.trans h.old) (h.exterior b hd hc)

end History
end LinearArboricity.Payment
