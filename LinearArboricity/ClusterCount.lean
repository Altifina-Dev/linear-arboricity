import LinearArboricity.ClusterCandidates

/-! Discard the candidates whose color is odd or is the receiver, and those
whose leaf already has positive degree in the receiver. -/

open scoped Classical
open Finset

namespace LinearArboricity.Cluster
universe u

variable {V : Type u} {d q : ℕ}

noncomputable def incidences (D : Finset V) (E : V → Finset V) : Finset (V × V) :=
  D.biUnion fun v => (E v).image (Prod.mk v)

@[simp] lemma mem_incidences {D : Finset V} {E : V → Finset V} {v w : V} :
    (v, w) ∈ incidences D E ↔ v ∈ D ∧ w ∈ E v := by
  simp [incidences]

lemma card_incidences (D : Finset V) (E : V → Finset V) :
    (incidences D E).card = ∑ x ∈ D, (E x).card := by
  unfold incidences
  rw [card_biUnion]
  · exact sum_congr rfl fun v _ => card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
  · intro x _ y _ hn
    refine disjoint_left.mpr fun z hx hy => ?_
    obtain ⟨_, _, rfl⟩ := mem_image.mp hx
    obtain ⟨_, _, he⟩ := mem_image.mp hy
    exact hn (Prod.mk.inj he).1.symm

lemma card_biUnion_bound {I E : Type*} [DecidableEq E] (A : Finset I) (B : I → Finset E) (x : ℝ)
    (h : ∀ i ∈ A, ((B i).card : ℝ) ≤ x) : ((A.biUnion B).card : ℝ) ≤ A.card * x := by
  have hh : ((A.biUnion B).card : ℝ) ≤ ∑ i ∈ A, ((B i).card : ℝ) := by
    exact_mod_cast (card_biUnion_le : (A.biUnion B).card ≤ ∑ i ∈ A, (B i).card)
  exact hh.trans (by simpa using sum_le_sum h)

variable [Fintype V] {G : SimpleGraph V} {θ γ ρ : ℝ}
  {S R : Finset (Pair V)} {D : Pair V → Finset V} {s : Pair V → ℕ}
  {M : Pair V → V → Finset V} {P : Pair V} {F : Fin q → SimpleGraph V} {r : Fin q}

lemma restricted_le (a : AfterExchanges G S d θ γ D s M R F r)
    (h : Scales θ γ ρ d) (hp : P ∈ R) (i : Fin q) :
    ((∑ v ∈ D P, (F i).degree v : ℕ) : ℝ) ≤ 10 * γ ^ 2 * d := by
  obtain ⟨hp', hn⟩ := a.active P hp
  have ht : threshold d γ (s P) ≤ γ * d := min_le_left _ _
  have h1 := mul_le_mul_of_nonneg_left ht (show 0 ≤ 10 * γ by have := h.positive; positivity)
  linarith only [h1, a.local_bound P hp' hn i]

set_option maxHeartbeats 600000 in
lemma AfterExchanges.count (a : AfterExchanges G S d θ γ D s M R F r)
    (h : Scales θ γ ρ d) (hg : 120000 * γ ^ 2 ≤ θ ^ 2)
    (hp : P ∈ R) (hd : oddCount F P.1 < need G S d P) :
    θ ^ 2 / 6000 * d * s P ≤
      (((remaining G S d D M R F r).filter fun e => e.part = P).card : ℝ) := by
  let W := (free S).filter fun w => (F r).degree w ≤ 1
  let A := incidences (D P) (fun v => M P v ∩ W)
  let C := (remaining G S d D M R F r).filter fun e => e.part = P
  let X := insert r (univ.filter fun i => Odd (cutSize (F i) P.1))
  let B := X.biUnion fun i => incidences (D P) (fun v => (F i).neighborFinset v)
  let Y := (D P).filter fun x => 0 < (F r).degree x
  let E := incidences Y (M P)
  let π := fun e : Candidate V q => (e.leaf, e.center)
  have hc : θ ^ 2 / 3000 * d * s P ≤ (A.card : ℝ) := by
    have he := a.candidates P hp
    change _ ≤ ∑ w ∈ W, (loadAt (D P) (M P) w : ℝ) at he
    rw [← Nat.cast_sum, load_sum, ← card_incidences] at he
    exact he
  have hx : X.card ≤ s P := by
    have h1 := card_insert_le r (univ.filter fun i => Odd (cutSize (F i) P.1))
    have h2 := (a.blocks P (a.active P hp).1 (a.active P hp).2).scale
    exact h1.trans ((Nat.succ_le_of_lt hd).trans h2)
  have hb : (B.card : ℝ) ≤ s P * (10 * γ ^ 2 * d) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx) (by positivity))
    unfold B
    apply card_biUnion_bound
    intro i _
    rw [card_incidences]
    exact restricted_le a h hp i
  have hy : Y.card ≤ ∑ x ∈ D P, (F r).degree x := by
    calc
      _ = ∑ _x ∈ Y, 1 := by simp
      _ ≤ ∑ x ∈ Y, (F r).degree x := sum_le_sum fun _ hv => (mem_filter.mp hv).2
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have he : (E.card : ℝ) ≤ 10 * γ ^ 2 * d * s P := by
    have hu := (Nat.cast_le.mpr hy).trans (restricted_le a h hp r)
    have hE : E.card ≤ Y.card * s P := by
      rw [show E = incidences Y (M P) by rfl, card_incidences]
      simpa using sum_le_sum (s := Y) (fun x hx => (a.selected P hp).limit x (mem_filter.mp hx).1)
    exact (by exact_mod_cast hE : (E.card : ℝ) ≤ Y.card * (s P : ℝ)).trans
      (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _))
  have hs : A ⊆ C.image π ∪ B ∪ E := by
    rintro ⟨v, w⟩ hw
    obtain ⟨hv, hmw⟩ := mem_incidences.mp hw
    obtain ⟨hm, hw'⟩ := mem_inter.mp hmw
    obtain ⟨hf, ha⟩ := mem_filter.mp hw'
    by_cases hz : 0 < (F r).degree v
    · exact mem_union_right _ (mem_incidences.mpr ⟨mem_filter.mpr ⟨hv, hz⟩, hm⟩)
    have hadj := (G.mem_neighborFinset v w).mp
      (mem_inter.mp ((a.selected P hp).edges v hv hm)).1
    have hg' := (exterior_adj G S v w).mpr ⟨hadj, Or.inr hf⟩
    obtain ⟨i, hi, _⟩ := (a.partition.2.2 v w).mp hg'
    apply mem_union_left
    by_cases hi' : i ∈ X
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi', mem_incidences.mpr
        ⟨hv, ((F i).mem_neighborFinset v w).mpr hi⟩⟩)
    · simp only [X, mem_insert, mem_filter, mem_univ, true_and, not_or] at hi'
      have hrem : Remaining G S d D M R F r ⟨P, v, w, i⟩ :=
        ⟨hp, hd, hv, hm, hi, hi'.1, hi'.2, ha, Nat.eq_zero_of_not_pos hz⟩
      exact mem_union_left _ (mem_image.mpr
        ⟨_, mem_filter.mpr ⟨mem_remaining.mpr hrem, rfl⟩, rfl⟩)
  have hn : A.card ≤ C.card + B.card + E.card :=
    (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)) _))
  have hr : (A.card : ℝ) ≤ C.card + (B.card : ℝ) + E.card := by exact_mod_cast hn
  change _ ≤ (C.card : ℝ)
  linarith only [hc, hb, he, hr, mul_le_mul_of_nonneg_right hg
    (show (0 : ℝ) ≤ d * (s P : ℝ) by positivity)]

end LinearArboricity.Cluster
