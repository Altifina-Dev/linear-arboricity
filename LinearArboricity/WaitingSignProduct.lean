import LinearArboricity.WaitingBalanced

/-! Initial signs on raw edges determine the multiplicative parity
condition of each component without a free leaf. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs Directions

variable {V E : Type*} {g : Ends E V} {c : Ends E Bool}
    {X Y S R F : Finset E} {r : ℕ} {u v : V} {e f : E} {s : E → Bool}
    {P : V → Prop}

lemma even_hub (h : ∑ e ∈ S, contribution g c v e (s e) = 0) : 2 ∣ degree g S v := by
  let D := endsAt g S v
  let p := positive c s
  have hh : (D.filter p).card = (D.filter fun a => ¬p a).card :=
    halves _ _ ((end_sum _ _ _ _ _).trans h)
  have he : (D.filter p).card + (D.filter fun a => ¬p a).card = degree g S v := by
    rw [← card_union_of_disjoint (disjoint_filter_filter_neg _ _ _),filter_union_filter_neg_eq]
    exact count_ends _ _ _
  exact ⟨(D.filter fun a => ¬p a).card,he.symm.trans (by rw [hh,two_mul])⟩

lemma product_one [Fintype V] (h : ∀ v, ∑ e ∈ S, contribution g c v e (s e) = 0) :
    ∏ e ∈ S, factor c e = 1 := by
  let D := S ×ˢ (univ : Finset Bool)
  let p := positive c s
  let z := fun a => if p a then (1:ℤ) else -1
  have hz : ∑ a ∈ D, z a = 0 := by
    rw [← sum_fiberwise D (tail g) z]
    exact sum_eq_zero fun v _ => (end_sum _ _ _ _ _).trans (h v)
  have hcard : (D.filter p).card = (D.filter fun a => ¬p a).card := halves _ _ hz
  have he : (D.filter p).card + (D.filter fun a => ¬p a).card = S.card * 2 := by
    rw [← card_union_of_disjoint (disjoint_filter_filter_neg _ _ _),filter_union_filter_neg_eq]
    simp [D]
  have hp : ∏ a ∈ D, z a = (-1:ℤ)^S.card := by
    rw [← prod_filter_mul_prod_filter_not D p]
    have hu : ∏ a ∈ D.filter p, z a = 1 :=
      prod_eq_one fun _ h => if_pos (mem_filter.mp h).2
    rw [hu,one_mul,← show (D.filter fun a => ¬p a).card = S.card by omega,← prod_const]
    exact prod_congr rfl fun _ h => if_neg (mem_filter.mp h).2
  have hf (e : E) : factor c e = -1 * ∏ b, z (e,b) := by
    have hz' (b : Bool) : z (e,b) = value (c e b) * value (s e) := by
      by_cases h : p (e,b)
      · rw [show z (e,b) = 1 from if_pos h,show c e b = s e from h]
        cases s e <;> decide
      · rw [show z (e,b) = -1 from if_neg h]
        have hn : c e b ≠ s e := h
        exact (show ∀ i j : Bool, i ≠ j → (-1:ℤ) = value i * value j by decide) _ _ hn
    simp only [Fintype.prod_bool,hz',factor]
    cases c e true <;> cases c e false <;> cases s e <;> decide
  simp_rw [hf]
  rw [prod_mul_distrib,prod_const,← prod_product,hp,← mul_pow]
  norm_num

noncomputable def portion (g : Ends E V) (S : Finset E) (v : V) (X : Finset E) :=
  X.filter fun e => joined g S v (g e false)

lemma portion_factor [Fintype V] (hx : X ⊆ S)
    (h : ∀ u, joined g S v u → ∑ e ∈ X, contribution g c u e (s e) = 0) :
    ∏ e ∈ portion g S v X, factor c e = 1 := by
  apply product_one (g := g) (s := s)
  intro w
  by_cases hw : joined g S v w
  · refine Eq.trans (sum_subset (filter_subset _ _) ?_) (h w hw)
    intro e he hn
    have hu (b) : g e b ≠ w := fun h' => hn (mem_filter.mpr ⟨he,
      hw.trans (h' ▸ joined_edge (g := g) (hx he) b false)⟩)
    simp [contribution,hu]
  · refine sum_eq_zero fun e he => ?_
    obtain ⟨he,hj⟩ := mem_filter.mp he
    have hu (b) : g e b ≠ w := fun h' => hw (h' ▸ hj.trans (joined_edge (hx he) false b))
    simp [contribution,hu]

lemma Strips.portion_eq [Fintype V] {T : Finset E} (h : Strips g c r S R)
    (ht : S ⊆ T) (v : V) :
    ∏ e ∈ portion g T v R, Signs.factor c e = ∏ e ∈ portion g T v S, Signs.factor c e := by
  induction h with
  | stop => rfl
  | @take S R X hx _ _ _ hb _ ih =>
    obtain ⟨s,hs⟩ := hb
    have hu := portion_factor (v := v) (hx.trans ht) (s := s) (fun u _ => hs u)
    have hh : portion g T v X ⊆ portion g T v S := filter_subset_filter _ hx
    have he : portion g T v (S \ X) = portion g T v S \ portion g T v X := by
      ext e
      simp only [portion,mem_filter,mem_sdiff]
      tauto
    rw [ih (sdiff_subset.trans ht),he]
    simpa only [hu,mul_one] using prod_sdiff hh (f := Signs.factor c)

variable [Fintype V] {a b : E → Bool}

lemma span_joined (hs : Spans g S ∅ univ F b) (hr : R ⊆ S) :
    joined g (F ∪ R) v u ↔ joined g S v u := by
  constructor
  · intro h T ht
    exact h T (fun e he => ht e (union_subset hs.subset hr he))
  · intro h T ht
    have hF (f) (hf : f ∈ F) : OnSide g (fun z => z ∈ T) f :=
      ⟨ht f (mem_union_left _ hf) false,ht f (mem_union_left _ hf) true⟩
    exact h T (fun e he d => ((same_iff _ _ _ d).mp
      (hs.covers _ (by simp [Same]) hF e he (by simp) (by simp))).mp)

lemma Prepared.piece_eq (p : Prepared g c S r F R a)
    (hs : Spans g S ∅ univ F b) (v : V) :
    ∏ e ∈ piece g (F ∪ R) v, factor c e = ∏ e ∈ piece g S v, factor c e := by
  have he : piece g (F ∪ R) v = portion g S v F ∪ portion g S v R := by
    ext e
    simp only [piece,portion,mem_filter,mem_union,span_joined hs (p.strips.sub.trans sdiff_subset)]
    tauto
  have hu : piece g S v = portion g S v F ∪ portion g S v (S \ F) := by
    ext e
    by_cases h : e ∈ F
    · simp [piece,portion,h,p.inside h]
    · simp [piece,portion,h]
  have hd : Disjoint F (S \ F) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have hd1 : Disjoint (portion g S v F) (portion g S v R) :=
    p.disjoint.mono (filter_subset _ _) (filter_subset _ _)
  have hd2 : Disjoint (portion g S v F) (portion g S v (S \ F)) :=
    hd.mono (filter_subset _ _) (filter_subset _ _)
  rw [he,hu,prod_union hd1,prod_union hd2,p.strips.portion_eq sdiff_subset]

lemma Prepared.second_all (p : Prepared g c S r F R a)
    (hs : Spans g S ∅ univ F b)
    (h : ∀ v, ¬P v → ∑ e ∈ S, contribution g c v e (s e) = 0) :
    ∃ f : E → Bool, ∀ v, ¬P v → ∑ e ∈ F ∪ R, contribution g c v e (f e) = 0 := by
  apply component_signs (fun v hv => p.parity v (even_hub (h v hv)))
  intro v hv
  rw [p.piece_eq hs]
  apply portion_factor (g := g) (s := s) (v := v) (S := S) (Subset.refl _)
  exact fun u hu => h u (hv u ((span_joined hs (p.strips.sub.trans sdiff_subset)).mpr hu))

end LinearArboricity.Terminal.Links
