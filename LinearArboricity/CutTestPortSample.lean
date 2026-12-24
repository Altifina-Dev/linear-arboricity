import LinearArboricity.CutTestPortExits

/-!
For each exit event only the first required number of old paths need
be tested. The choice can be made before exposing any of their marks.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open LinearArboricity.Scale Body Fragments

variable {V Y I : Type*} [Fintype V] [Fintype I] [Fintype Y] {k d : ℕ}
    {M : SimpleGraph V} {R : I → Fin k → Y → Finset V}
    {T : I → Payment.Task Y k} {q t : ℝ} {e : Sym2 V} {i : I} {c : Fin k}
    {P : Finset I → Prop} {L : Sym2 V → Prop} {A B : Finset I}

noncomputable def cutoff (d : ℕ) := ⌊L2 d^25⌋₊

noncomputable def countLimit (d : ℕ) := (n0 d ^ 3) ^ (1 + (3*cutoff d+1)*cutoff d)

lemma frequency_from_cover {J Z C H : Type*} [Fintype C] [Fintype H] [Fintype J] {N m : ℕ}
    (U : J → Finset Z) (hv : ∀ j, (U j).card ≤ N)
    (hu : ∀ v, ∃ A : Finset J, A.card ≤ N ∧ ∀ j, v ∈ U j → j ∈ A)
    (hi : Fintype.card C ≤ N) (hn : 2 ≤ N) (g : H → C) (P : H → Finset J)
    (he : ∀ x y, g x = g y → P x = P y → x = y)
    (hp : ∀ l, (P l).card ≤ m) (hl : ∀ l, Linked (meet U) (P l)) (j : J) :
    (univ.filter fun l ↦ j ∈ P l).card ≤ N^(1 + (3*m+1)*m) := by
  refine family_frequency hv ?_ hi hn g P he hp hl j
  intro v
  obtain ⟨A,hA,hv⟩ := hu v
  exact (card_le_card (fun i h ↦ hv i (mem_filter.mp h).2)).trans hA


lemma ExitSupply.count (a : ExitSupply M R L P d) (b : Post T M R d q t)
    (s : StageSize d k q) (i : I) :
    (univ.filter fun z : ConnectedCase M R P ↦ i ∈ z.val.2).card ≤ countLimit d := by
  have hh : 2 ≤ n0 d := by
    exact_mod_cast (show (2:ℝ) ≤ n0 d by linarith only [s.large.bounds.large])
  have hn : 2 ≤ n0 d^3 := by
    exact hh.trans (le_self_pow₀ (le_trans (by decide : 1 ≤ 2) hh) (by decide : 3 ≠ 0))
  have hk : Fintype.card (Fin k) ≤ n0 d^3 := by
    rw [Fintype.card_fin]
    exact (s.small.trans s.large.dom).trans
      (le_self_pow₀ (le_trans (by decide : 1 ≤ 2) hh)
        (by decide : 3 ≠ 0))
  unfold countLimit
  refine frequency_from_cover (m := cutoff d) (N := n0 d^3) (reaches M R) (b.few_paths s)
    (fun e ↦ ⟨_,(b.toSites.few_owners e).trans hn,fun _ h ↦ mem_filter.mpr ⟨mem_univ _,h⟩⟩) hk hn
    (fun z : ConnectedCase M R P ↦ z.val.1) (fun z ↦ z.val.2)
    (fun _ _ h h' ↦ Subtype.ext (Prod.ext h h'))
    ?_ (fun z ↦ z.property.2.2) i
  exact fun z ↦ Nat.le_floor (a.size _ z.property.2.1)

lemma ExitSupply.bound (a : ExitSupply M R L P d) (b : Post T M R d q t)
    (s : StageSize d k q) (X : ConnectedCase M R P → Finset (Sym2 V))
    (h : ∀ z, X z ⊆ exits M R L z.val.1 z.val.2) (x : V) :
    ((univ.filter fun z ↦ x ∈ pathEnds (X z)).card:ℝ) ≤ exp (√(d:ℝ)) := by
  let U (e : Sym2 V) := univ.filter fun i ↦ e ∈ reaches M R i
  let A (i : I) := univ.filter fun z : ConnectedCase M R P ↦ i ∈ z.val.2
  let B := (M.incidenceFinset x).biUnion U
  have h₀ : (M.incidenceFinset x).card ≤ 1 := by
    rw [card_incidenceFinset_eq_degree]
    exact b.mate x
  have h₁ : B.card ≤ 2 :=
    (card_biUnion_le_card_mul _ U 2 (fun e _ ↦ b.toSites.few_owners e)).trans
      (Nat.mul_le_mul_right _ h₀)
  have he : (univ.filter fun z ↦ x ∈ pathEnds (X z)) ⊆ B.biUnion A := by
    intro z hz
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp (mem_filter.mp hz).2
    have hh := h z he
    obtain ⟨i,hi,hu⟩ := exit_incident hh
    refine mem_biUnion.mpr ⟨i,mem_biUnion.mpr ⟨e,?_,mem_filter.mpr ⟨mem_univ _,hu⟩⟩,
      mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    rw [incidenceFinset_eq_filter]
    exact mem_filter.mpr ⟨(mem_filter.mp hh).1,Sym2.mem_toFinset.mp hx⟩
  have hh : (univ.filter fun z ↦ x ∈ pathEnds (X z)).card ≤ 2 * countLimit d :=
    (card_le_card he).trans ((card_biUnion_le_card_mul B A _ (fun i _ ↦ a.count b s i)).trans
      (Nat.mul_le_mul_right _ h₁))
  exact (Nat.cast_le.mpr hh).trans (family_estimate b.large (Nat.floor_le (pow_nonneg
    b.large.regular.pos.le _)))

theorem ExitSupply.sample (a : ExitSupply M R L P d) (b : Post T M R d q t)
    (s : StageSize d k q) :
    ∃ X : ConnectedCase M R P → Finset (Sym2 V), ExitTests M X d ∧
      ∀ f : V → Bool, ∀ z : ℝ, (∀ e, z ≤ ((markedPairs (X e) f).card:ℝ)) →
        ∀ c (A : Finset I), A.Nonempty → P A →
          z ≤ ((markedPairs (exits M R L c A) f).card:ℝ) := by
  choose X hx he using fun e : ConnectedCase M R P ↦
    exists_subset_card_eq (Nat.ceil_le.mpr (a.many e.val.1 e.val.2 e.property.1 e.property.2.1))
  refine ⟨X,⟨fun z ↦ (hx z).trans (filter_subset _ _),?_,?_,a.bound b s X hx⟩,?_⟩
  · intro z
    rw [he z]
    exact Nat.le_ceil _
  · intro z
    rw [he z]
    exact Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ s.large.regular.one))
  · intro f z hz
    exact a.extend f z (fun e ↦ (hz e).trans
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (hx e)))))

end LinearArboricity.Cycles.StageRanks
