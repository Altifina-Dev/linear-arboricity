import LinearArboricity.PaymentBundle
import LinearArboricity.PaymentBags

/-! The two protection requirements for splitting a remainder.
First guard neighborhoods of the entire residual graph. Then guard
the vertex sets of the cycles in the retained colors. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Body Scale Waiting Splitting Terminal

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k : ℕ}
    {G H L M : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η : ℝ}

variable {E : SimpleGraph V}

lemma degree_sub (h : E ≤ H) (X : Finset V) (v : V) :
    degIn E X v ≤ degIn H X v := by
  refine card_le_card (inter_subset_inter ?_ (Subset.refl _))
  exact fun u hu => (mem_neighborFinset _ _ _).mpr (h ((mem_neighborFinset _ _ _).mp hu))

lemma ranks_sub (hr : Ranks G H p a) (h : E ≤ H) : Ranks G E p a := by
  refine ⟨hr.degree,h.trans hr.sub,hr.distinct,fun x v hv => ?_⟩
  apply lt_of_le_of_lt _ (hr.few x v hv)
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro y hy
  obtain ⟨hy,ha⟩ := mem_filter.mp hy
  obtain ⟨hy,hb⟩ := mem_inter.mp hy
  exact mem_filter.mpr ⟨mem_inter.mpr
    ⟨(mem_neighborFinset _ _ _).mpr (h ((mem_neighborFinset _ _ _).mp hy)),hb⟩,ha⟩

noncomputable def near (H : SimpleGraph V) (u : V) := Protect.indicator (H.neighborFinset u)

lemma neighborhood (hl : Pool.Large p) (h : ∀ v, H.degree v ≤ p) :
    Protect.Measures (near H) (fun _ => (p:ℝ)) 6 p := by
  refine ⟨fun i v => ?_,fun i => ?_,fun i => ?_,fun v => ?_⟩
  · unfold near Protect.indicator
    split <;> norm_num
  · unfold near
    rw [Protect.indicator_sum,inter_univ,card_neighborFinset_eq_degree]
    exact Nat.cast_le.mpr (h i)
  · exact (pow_le_pow_left₀ (zero_le_one.trans hl.growth.log_degree.le) hl.log 12).trans
      ((pow_le_pow_right₀ hl.regular.one (by decide : 12 ≤ 5000)).trans
        (hl.separate.trans (four_le hl)))
  · have hs : (univ.filter fun i => 0 < near H i v) ⊆ H.neighborFinset v := by
      intro i hi
      have hh := (mem_filter.mp hi).2
      by_contra hn
      have he : v ∉ H.neighborFinset i := fun hv =>
        hn ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hv).symm)
      simp [near,Protect.indicator,he] at hh
    exact (card_le_card hs).trans ((h v).trans (by simpa using Nat.pow_le_pow_right (show 0 < p by exact_mod_cast hl.regular.dpos) (by decide : 1 ≤ 6)))

lemma add_blocked (h : ∀ v, (degIn H X v:ℝ) ≤ η*p/2)
    (hy : ∀ i, ∑ v ∈ Y \ X, near H i v ≤ K/log p * p)
    (hb : K/log p ≤ η/2) (he : E ≤ H) (v : V) :
    (degIn E Y v:ℝ) ≤ η*p := by
  have hh : Y ⊆ X ∪ (Y \ X) := by
    intro x hx
    by_cases hn : x ∈ X
    · exact mem_union_left _ hn
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hn⟩)
  have hc := hy v
  unfold near at hc
  rw [Protect.indicator_sum] at hc
  change (degIn H (Y \ X) v:ℝ) ≤ _ at hc
  refine (Nat.cast_le.mpr ((degree_sub he Y v).trans (degIn_mono H hh v))).trans
    ((degIn_union H _ _ v).trans ?_)
  linarith only [h v,hc,mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) p)]

noncomputable def older (F : Fin k → SimpleGraph V) := univ.biUnion fun i => Clean.rings (F i)

lemma watch_rings {F : Fin k → SimpleGraph V} (hp : Pool.Large p) (hk : k ≤ p)
    (hd : ∀ j v, (F j).degree v ≤ 2) (hg : ∀ j, Directions.Girth (F j) (Free.target p)) :
    Protect.Measures (Protect.exterior (older F)) (Protect.exteriorSize (older F)) 6 p := by
  refine ⟨fun i v => ?_,fun i => ?_,fun i => ?_,fun v => ?_⟩
  · unfold Protect.exterior Protect.indicator
    split <;> norm_num
  · unfold Protect.exterior Protect.exteriorSize
    rw [Protect.indicator_sum,inter_univ]
  · obtain ⟨j,_,hj⟩ := mem_biUnion.mp i.property
    exact Clean.Ring.size (mem_filter.mp hj).2 (hd j) hp (hg j)
  · let Q (j : Fin k) := (Clean.rings (F j)).filter fun X => v ∈ X
    have hq (j) (_ : j ∈ univ) : (Q j).card ≤ 1 := by
      refine card_le_one.mpr fun X hx Y hy => ?_
      obtain ⟨hx,hh⟩ := mem_filter.mp hx
      obtain ⟨hy,hu⟩ := mem_filter.mp hy
      exact Clean.Ring.unique (mem_filter.mp hx).2 (hd j) (mem_filter.mp hy).2 hh hu
    have hn : (univ.biUnion Q).card ≤ p^6 := by
      refine (card_biUnion_le_card_mul _ _ _ hq).trans ?_
      rw [mul_one,card_univ,Fintype.card_fin]
      exact hk.trans (by simpa using Nat.pow_le_pow_right (show 0 < p by exact_mod_cast hp.regular.dpos) (by decide : 1 ≤ 6))
    refine le_trans (card_le_card_of_injOn (fun i : ↥(older F) => i.val) ?_
      (fun _ _ _ _ h => Subtype.ext h)) hn
    intro i hi
    have hv : v ∈ i.val := by
      by_contra ht
      have hh := (mem_filter.mp hi).2
      simp [Protect.exterior,Protect.indicator,ht] at hh
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp i.property
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨h,hv⟩⟩

end LinearArboricity.Payment.Prime
