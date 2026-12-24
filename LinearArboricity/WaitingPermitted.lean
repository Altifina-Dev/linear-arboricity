import LinearArboricity.WaitingDefects

/-! Simultaneous control of retained weights at cost two. The read set of
each event contains only the coordinates with a nonzero coefficient. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Terminal
open LocalLemma Sampling

universe u

variable {V : Type*} {E I : Type u} [Fintype E] [Fintype I] {F S : Finset E}
    {r : E → V} {m : E → E} {p a t u' H N C : ℝ} {w : I → E → ℝ}
    {U : I → Finset E} {B : I → ℝ}

lemma Pairing.columns (h : Pairing F r m) (hc : ∀ i, ((univ.filter fun j => i ∈ U j).card : ℝ) ≤ N)
    (e : E) : ((univ.filter fun j => e ∈ (U j).image (key m)).card : ℝ) ≤ 2*N := by
  let T (f : E) := univ.filter fun j => f ∈ U j
  have hs : (univ.filter fun j => e ∈ (U j).image (key m)) ⊆ T e ∪ T (m e) := by
    intro j hj
    obtain ⟨f,hf,he⟩ := mem_image.mp (mem_filter.mp hj).2
    unfold key at he
    split at he
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, he ▸ hf⟩)
    · rw [← he, h.invol]
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hf⟩)
  have he := (card_le_card hs).trans (card_union_le _ _)
  rw [two_mul]
  refine le_trans ?_ (add_le_add (hc e) (hc (m e)))
  exact_mod_cast he

lemma Pairing.batch (h : Pairing F r m) (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (ha : 0 ≤ a) (hw : ∀ i, ∀ e ∈ U i, |w i e| ≤ a)
    (ht : 0 ≤ t) (hh : ∀ i, H + t^2/8*((U i).card * (2*a)^2) ≤ t * B i)
    (hc : 0 ≤ C) (hrow : ∀ i, 4*(1 + 2*(U i).card*C) ≤ H)
    (hcol : ∀ e, ((univ.filter fun j => e ∈ U j).card : ℝ) ≤ N) :
    RootTests (fun _ : E => pairLaw p)
      (fun x => ∀ i, |kept_weight m (U i) (w i) x - p*(∑ e ∈ U i, w i e)| ≤ B i)
      (2*N*exp (-H/4)) C := by
  let T i := (U i).image (key m)
  let bad i x := B i < |kept_weight m (U i) (w i) x - p*(∑ e ∈ U i, w i e)|
  refine RootTests.of_events T bad (fun _ => H) ?_ ?_ hc ?_ ?_ ?_
  · intro i x y he
    unfold bad
    rw [kept_read m (U i) (w i) x y he]
  · intro i
    exact h.tail ha (hw i) hp hp' ht (hh i)
  · intro i
    have hu : ((T i).card : ℝ) ≤ (U i).card := Nat.cast_le.mpr card_image_le
    linarith only [hrow i, mul_le_mul_of_nonneg_right hu hc]
  · intro e
    exact total_weight e (h.columns hcol e) (fun _ => le_rfl)
  · exact fun _ hall i => le_of_not_gt (hall i)

variable {g : Signs.Ends E V} {b : E → Bool} {A Z : Finset V}

noncomputable def feeSet (g : Signs.Ends E V) (F : Finset E) (b : E → Bool)
    (m : E → E) (Z : Finset V) := F.filter fun i => fee g b m Z i ≠ 0

omit [Fintype E] in
lemma feeSet_subset (g : Signs.Ends E V) (F : Finset E) (b : E → Bool)
    (m : E → E) (Z : Finset V) :
    feeSet g F b m Z ⊆ Z.biUnion (requests g F b m) := by
  intro i hi
  obtain ⟨hf,hh⟩ := mem_filter.mp hi
  have hv : (Z ∩ permits g b m i).Nonempty := by
    by_contra ht
    rw [fee, not_nonempty_iff_eq_empty.mp ht,card_empty,Nat.cast_zero] at hh
    contradiction
  obtain ⟨v,hv⟩ := hv
  obtain ⟨hz,hu⟩ := mem_inter.mp hv
  exact mem_biUnion.mpr ⟨v,hz,mem_filter.mpr ⟨hf,hu⟩⟩

omit [Fintype E] in
lemma Spans.fee_card (h : Spans g S A Z F b)
    (a : Pairing F (fun e => g e (!(b e))) m) (Y : Finset V) :
    (feeSet g F b m Y).card ≤ Y.card * 3 := by
  refine (card_le_card (feeSet_subset _ _ _ _ _)).trans (card_biUnion_le.trans
    ((sum_le_sum (s := Y) (fun v _ => h.requests_le a v)).trans ?_))
  rw [sum_const, smul_eq_mul]

lemma Spans.permission_bound (h : Spans g S A Z F b)
    (a : Pairing F (fun e => g e (!(b e))) m) (Y : Finset V)
    (hp : 0 ≤ p) {x : E → Option Bool}
    (ht : |kept_weight m (feeSet g F b m Y) (fee g b m Y) x -
      p * (∑ e ∈ feeSet g F b m Y, fee g b m Y e)| ≤ u') :
    ((Y.filter fun v => ¬ Disjoint (kept m x) (requests g F b m v)).card : ℝ) ≤
      3*p*Y.card + u' := by
  have he : kept_weight m (feeSet g F b m Y) (fee g b m Y) x =
      kept_weight m F (fee g b m Y) x := by
    refine sum_subset (filter_subset _ _) ?_
    intro e he hn
    have hh : fee g b m Y e = 0 := of_not_not fun h' => hn (mem_filter.mpr ⟨he,h'⟩)
    simp [hh]
  have hu : ∑ e ∈ feeSet g F b m Y, fee g b m Y e ≤ Y.card * (3 : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => Nat.cast_nonneg _)).trans (h.fees a Y)
  rw [he] at ht
  exact (held g F b m Y x).trans (by
    linarith only [(abs_le.mp ht).2, mul_le_mul_of_nonneg_left hu hp])

end LinearArboricity.Terminal
