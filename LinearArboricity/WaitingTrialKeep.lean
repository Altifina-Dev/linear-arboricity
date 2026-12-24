import LinearArboricity.WaitingTrialLaw

/-! Simultaneous retention subject to the score tests on activated
vertices and defect tests on the hubs of each expander. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Signs Splitting Links

universe u

variable {V A U J : Type u} {I : Type*} [Fintype V] [Fintype A] [Fintype I] [Fintype U]
    [Fintype J] {T K : Finset V} {P : U → J} {β ε : ℝ} {D : Input V I U}
    {G : SimpleGraph V} {p : V → V → Bool}
    {Q : Finset (Option U)} {score : A → ↥T → ℝ} {sample : A → Finset ↥T}

noncomputable def family (P : U → J) (j : J) : Finset (Option U) :=
  (univ.filter fun v => P v = j).image some

omit [Fintype J] in
lemma family_unique (P : U → J) (i j : J) (v : Option U)
    (hi : v ∈ family P i) (hj : v ∈ family P j) : i = j := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,hh⟩ := mem_image.mp hj
  cases Option.some.inj hh
  exact (mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2

noncomputable def column {E : Type*} (sample : A → Finset E) (e : E) :=
  ((univ.filter fun i => e ∈ sample i).card : ℝ)

structure Margins (T : Finset V) (score : A → ↥T → ℝ) (sample : A → Finset ↥T)
    (P : U → J) (β ε : ℝ) where
  n : ℝ
  N : ℝ
  H : ℝ
  t : ℝ
  C : ℝ
  hs : ∀ i, ∀ e ∈ sample i, |score i e| ≤ 2
  hu : ∀ i, ε ≤ β/2 * ∑ e ∈ sample i, score i e
  hp : 0 ≤ β
  hp' : β ≤ 1/2
  ht : 0 ≤ t
  hc : 0 ≤ C
  hr : ∀ i, ((sample i).card : ℝ) ≤ n
  hr' : ∀ j, 3 * ((family P j).card : ℝ) ≤ n
  hcol : ∀ e, column sample e ≤ N
  hh : H + t^2/8*(n * (2*2)^2) ≤ t * ε
  hrow : 4*(1 + 2*n*C) ≤ H
  hcost : 2*N*exp (-H/4) + 2*2*exp (-H/4) ≤ C

structure Awards (T : Finset V) (score : A → ↥T → ℝ) (sample : A → Finset ↥T)
    (P : U → J) (β ε : ℝ) (K : Finset V) (Q : Finset (Option U)) : Prop where
  subset : K ⊆ T
  reward : ∀ i, β/2 * (∑ e ∈ sample i, score i e) ≤
    ∑ e ∈ sample i, if e.val ∈ K then score i e else 0
  fee : ∀ j, (((family P j) ∩ Q).card : ℝ) ≤ 3*β*(family P j).card + ε

private lemma intersection {E : Type*} {a b : Finset E} {e : E}
    (h : e ∈ a ∧ e ∈ b) : e ∈ a ∩ b := mem_inter.mpr h

omit [Fintype V] in
theorem Margins.keep (h : Margins T score sample P β ε) (g : Ends ↥T (Option U)) :
    ∃ (K : Finset V) (Q : Finset (Option U)), Awards T score sample P β ε K Q ∧
      ∀ X : Option U → Prop, (∀ e : ↥T, e.val ∉ K → OnSide g X e) →
        (∃ e, ¬OnSide g X e) → ∃ v ∈ Q, X v := by
  obtain ⟨K,Q,hK,hQ,hp⟩ := keep_components g h.hp h.hp' h.ht h.hc h.hs h.hu
    (family_unique P) h.hr h.hr' h.hcol h.hh h.hrow h.hcost
  have he (e : ↥T) : e.val ∈ K.image Subtype.val ↔ e ∈ K :=
    by
      constructor
      · intro hh
        obtain ⟨a,ha,hh⟩ := mem_image.mp hh
        exact (Subtype.ext hh : a = e) ▸ ha
      · exact mem_image_of_mem _
  refine ⟨K.image Subtype.val,Q,⟨?_,?_,?_⟩,fun X h => hp X (fun e hn => h e (mt (he e).mp hn))⟩
  · intro v hv
    obtain ⟨e,_,rfl⟩ := mem_image.mp hv
    exact e.property
  · intro i
    refine le_trans (hK i) (le_of_eq (sum_congr rfl fun e _ => ?_))
    by_cases h : e ∈ K
    · rw [if_pos h,if_pos ((he e).mpr h)]
    · rw [if_neg h,if_neg (mt (he e).mp h)]
  · intro j
    refine le_trans ?_ (hQ j)
    exact Nat.cast_le.mpr (card_le_card fun _ h => intersection (mem_inter.mp h))

theorem Margins.place (h : Margins T score sample P β ε)
    (hf : D.FitsIn G T p) (he : Exposed G T p)
    (hd : ∀ u, ∑ i ∈ atHub D.node u, value (D.side i) = 0) :
    ∃ (K : Finset V) (Q : Finset (Option U)) (s : Sym2 V → Bool)
      (S : Free.Slots G s) (pos : D.Choice G T p Q → Free.Slots.Position V (Extra Q)),
        Awards T score sample P β ε K Q ∧ (D.pad G T p).Placement K p Q S pos := by
  obtain ⟨K,Q,hK,hp⟩ := h.keep ((D.pad G T p).trial G T p)
  obtain ⟨s,S,pos,hh⟩ := Input.placement hf.pad he hK.subset hp (Input.pad_equal hd _ _ _ _)
  exact ⟨K,Q,s,S,pos,hK,hh⟩

end LinearArboricity.Terminal.Project
