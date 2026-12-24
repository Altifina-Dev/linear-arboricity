import LinearArboricity.WaitingReservePrescribe

/-! Initial division of every group. The resulting parts can be
used at any choice of hubs and coefficients in the next split. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Fragments Links Scale Body Scores Directions

universe u

variable {V J W : Type u} [Fintype W] [Fintype J] [Fintype V]
    {I : Type*} [Fintype I] {G : SimpleGraph V} {k d K c : ℕ} {task : J → Task V k}
    {limit q t low η : ℝ} {L : W → SimpleGraph V} {tags : J → W → V → Finset I}
    {loc : I → W × V} {i : W} {B : Finset J} {v : V}

structure ReserveScale (c d : ℕ) (η : ℝ) : Prop where
  lower : 36 ≤ c
  product : 38 ≤ η*c
  large : 80 ≤ η*L2 d
  choices : (2:ℝ)^(2*c) ≤ L2 d

lemma ReserveScale.degree (h : ReserveScale c d η) : ((2*c:ℕ):ℝ) ≤ L2 d := by
  refine le_trans ?_ h.choices
  exact_mod_cast (Nat.lt_two_pow_self (n := 2*c)).le

lemma ReserveScale.halves (h : ReserveScale c d η) : (Fintype.card (Half c):ℝ) ≤ L2 d :=
  le_trans (Nat.cast_le.mpr (half_count c)) (by exact_mod_cast h.choices)

omit [Fintype W] [Fintype I] in
lemma weight_lower (h : Subjects task d q t) (hb : B.Nonempty) :
    d/L2 d^24 ≤ ∑ j ∈ B, weight d (task j).J := by
  obtain ⟨j,hj⟩ := hb
  have hp := h.large.regular
  exact ((h.sites j).expander.lower hp).trans
    (single_le_sum (f := fun i => weight d (task i).J) (fun i _ =>
      (div_nonneg hp.dpos.le (pow_nonneg hp.pos.le _)).trans
        ((h.sites i).expander.lower hp)) hj)

omit [Fintype W] [Fintype I] in
lemma initial_score (h : Subjects task d q t) (hd : Transfer.Large K d)
    (ht : Room tags task c) (hu : Distinct tags) (hl : limit ≤ 2*d)
    (hg : ∀ i, Girth (L i) (blockSize d 1000)) (hc : ReserveScale c d η)
    (he : ∀ i B, qualify G task d limit B → Escape task tags d c η i B)
    (a : Query W G task d limit) :
    demand d ≤ activation d / Fintype.card (Half c) *
      (∑ x ∈ initial tags a, valueAt L tags c a x) - margin d c := by
  haveI := half_nonempty c
  refine margin_mean h.large (by have := hc.lower; omega) hc.large
    (weight_lower h a.2.property.1) (by positivity) hc.halves ?_
  rw [initial,sum_image (pin_mk _).injOn]
  exact reward_bound h hd ht hu a.2.property hl (hg a.1) hc.lower hc.product (he _ _ a.2.property)

theorem reserve (h : Subjects task d q t) (hd : Transfer.Large K d)
    (hk : Transfer.r0*12+6 ≤ K) (hG : ∀ v, G.degree v ≤ d) (hw : Fintype.card W ≤ d)
    (ht : Room tags task c) (hu : Distinct tags) (hl : limit ≤ 2*d)
    (hg : ∀ i, Girth (L i) (blockSize d 1000)) (hc : ReserveScale c d η)
    (he : ∀ i B, qualify G task d limit B → Escape task tags d c η i B)
    (hx : ∀ j i v e, e ∈ tags j i v → loc e = (i,v)) (hs : Space (sheets L) loc c) :
    ∃ (T : Finset (W × V)) (p : W × V → W × V → Bool) (part : I → Bool)
      (R : W → Qualified G task d limit → Finset V),
      Saved L tags T p part R (margin d c) ∧
      Free.Slots.Sparse (sheets L) T (window d) ∧
      ∀ D : Input (W × V) I (J × W), (∀ e, D.place e = (loc e,part e)) →
        Within D (sheets L) T p c := by
  have hc' : 0 < c := by have := hc.lower; omega
  haveI := half_nonempty c
  obtain ⟨n⟩ := hs.numbers hc'
  obtain ⟨z,hz⟩ := prescribe (G := G) (task := task) (d := d) n hx limit
  have hdeg v := (Nat.le_add_right _ _).trans (hs v)
  have hc'' (a : Query W G task d limit) :
      ((initial tags a).card:ℝ) ≤ 2*L2 d^12*d :=
    (Nat.cast_le.mpr (card_image_le.trans (card_le_card (present_sub ht _ _)))).trans
      (grounds_size h a.2.property hl)
  have hb (a : Query W G task d limit) (x) (_ : x ∈ initial tags a) :
      0 ≤ valueAt L tags c a x ∧ valueAt L tags c a x ≤ (↑(2*c:ℕ):ℝ) :=
    ⟨Nat.cast_nonneg _,Nat.cast_le.mpr ((score_le _ _ _).trans (by omega))⟩
  have hm (x) : Project.column
      (initial tags : Query W G task d limit → Finset (W × V)) x ≤ exp (Scores.unit d) := by
    refine query_column h hd hk hG hw hl _ _ x.2 ?_
    intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    exact present_sub ht _ _ hv
  obtain ⟨y,hy,hsp⟩ := SparsePaths.activate h.large hd (by omega) hc.degree hdeg hb hc'' hm z
    (initial_score h hd ht hu hl hg hc he)
  exact ⟨_,_,_,_,hz.saved ht hy,hsp,fun _ hp => n.within y _ hp⟩

end LinearArboricity.Terminal.Project
