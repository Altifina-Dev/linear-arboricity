import LinearArboricity.ChoiceRound
import LinearArboricity.ChoiceHeight

/-! Encoding a labelled edge by the three vertices it uses. -/

open scoped Classical
open Finset SimpleGraph

namespace LinearArboricity.Cycles.Nibble

universe u

variable {V : Type u} {n : ℕ} {M : SimpleGraph V} {A : Fin n → SimpleGraph V}

abbrev Link (V : Type u) (n : ℕ) := Fin n × Sym2 V
abbrev Point (V : Type u) (n : ℕ) := Fin n ⊕ V

noncomputable local instance (priority := 2500) pointDec : DecidableEq (Point V n) :=
  fun _ _ ↦ Classical.propDecidable _

noncomputable def vertices (e : Link V n) : Finset (Point V n) :=
  insert (.inl e.1) (e.2.toFinset.map ⟨Sum.inr, Sum.inr_injective⟩)

noncomputable def labels (V : Type u) (C : Finset (Fin n)) : Finset (Point V n) :=
  C.map ⟨Sum.inl, Sum.inl_injective⟩

@[simp] theorem label_mem {e : Link V n} {j : Fin n} :
    Sum.inl j ∈ vertices e ↔ j = e.1 := by simp [vertices]

@[simp] theorem path_mem {e : Link V n} {x : V} :
    Sum.inr x ∈ vertices e ↔ x ∈ e.2 := by simp [vertices]

@[simp] theorem label_control {C : Finset (Fin n)} {j : Fin n} :
    Sum.inl j ∈ labels V C ↔ j ∈ C := by simp [labels]

@[simp] theorem path_control {C : Finset (Fin n)} {x : V} :
    Sum.inr x ∉ labels V C := by simp [labels]

@[simp] theorem labels_card (C : Finset (Fin n)) :
    (labels V C).card = C.card := card_map _

variable [Fintype V]

noncomputable def triples (A : Fin n → SimpleGraph V) : Finset (Link V n) :=
  univ.filter fun e ↦ e.2 ∈ (A e.1).edgeSet

@[simp] theorem mem_triples {e : Link V n} :
    e ∈ triples A ↔ e.2 ∈ (A e.1).edgeSet := by simp [triples]

theorem triple_card (e : Link V n) (he : e ∈ triples A) : (vertices e).card = 3 := by
  have hn := (A e.1).not_isDiag_of_mem_edgeSet (mem_triples.mp he)
  rw [vertices, card_insert_of_notMem (by simp), card_map, Sym2.card_toFinset, if_neg hn]

theorem label_incidence (A : Fin n → SimpleGraph V) (j : Fin n) (p : Sym2 V → Prop)
    [DecidablePred p] :
    ((triples A).filter fun e ↦ Sum.inl j ∈ vertices e ∧ p e.2).card =
      ((A j).edgeFinset.filter p).card := by
  apply card_bij (fun e _ ↦ e.2)
  · intro e he
    obtain ⟨he, hj, hp⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_edgeFinset.mpr (by rw [label_mem.mp hj]; exact mem_triples.mp he), hp⟩
  · intro e he f hf h
    exact Prod.ext ((label_mem.mp (mem_filter.mp he).2.1).symm.trans
      (label_mem.mp (mem_filter.mp hf).2.1)) h
  · intro e he
    obtain ⟨he, hp⟩ := mem_filter.mp he
    exact ⟨(j, e), mem_filter.mpr ⟨mem_triples.mpr (mem_edgeFinset.mp he), label_mem.mpr rfl, hp⟩, rfl⟩

theorem label_degree (A : Fin n → SimpleGraph V) (j : Fin n) :
    deg vertices (triples A) (Sum.inl j) = (A j).edgeFinset.card := by
  have he := label_incidence A j (fun _ ↦ True)
  rw [filter_true] at he
  refine Eq.trans (congrArg Finset.card ?_) he
  ext e
  simp

theorem path_degree (A : Fin n → SimpleGraph V) (x : V) :
    deg vertices (triples A) (Sum.inr x) = ∑ j, (A j).degree x := by
  have he (j) : (A j).degree x = ((A j).edgeFinset.filter fun e ↦ x ∈ e).card := by
    rw [← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree]
  simp_rw [he]
  have hu (j) : (A j).edgeFinset = univ.filter fun e ↦ e ∈ (A j).edgeSet := by
    ext e
    simp
  simp_rw [hu]
  simp only [deg, triples, filter_filter, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type, path_mem]

theorem pair_bound (sep : Pairwise fun i j ↦ Disjoint (A i).edgeSet (A j).edgeSet)
    (two : ∀ j x, (A j).degree x ≤ 2) (x y : Point V n) (hxy : x ≠ y) :
    ((triples A).filter fun e ↦ x ∈ vertices e ∧ y ∈ vertices e).card ≤ 2 := by
  have hi (j : Fin n) (z : V) :
      ((triples A).filter fun e ↦ Sum.inl j ∈ vertices e ∧ Sum.inr z ∈ vertices e).card ≤ 2 := by
    have he := label_incidence A j (fun e ↦ z ∈ e)
    have hb : ((A j).edgeFinset.filter fun e ↦ z ∈ e).card ≤ 2 := by
      rw [← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree]
      exact two _ _
    refine le_trans (card_le_card ?_) (he.le.trans hb)
    intro e he'
    obtain ⟨he', hj, hz⟩ := mem_filter.mp he'
    exact mem_filter.mpr ⟨he', hj, path_mem.mp hz⟩
  cases x with
  | inl j =>
    cases y with
    | inl k =>
      have hn : j ≠ k := fun h ↦ hxy (congrArg Sum.inl h)
      have hz : ((triples A).filter fun e ↦ Sum.inl j ∈ vertices e ∧ Sum.inl k ∈ vertices e) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
        obtain ⟨_, hj, hk⟩ := mem_filter.mp he
        exact hn ((label_mem.mp hj).trans (label_mem.mp hk).symm)
      rw [hz, card_empty]
      decide
    | inr z => exact hi j z
  | inr z =>
    cases y with
    | inl j => simpa only [and_comm] using hi j z
    | inr w =>
      have hn : z ≠ w := fun h ↦ hxy (congrArg Sum.inr h)
      have he (e : Link V n) (hz : Sum.inr z ∈ vertices e) (hw : Sum.inr w ∈ vertices e) :
          e.2 = s(z, w) := by
        obtain ⟨v, hv⟩ := Sym2.mem_iff_exists.mp (path_mem.mp hz)
        have h := path_mem.mp hw
        rw [hv, Sym2.mem_iff] at h
        rw [hv, h.resolve_left hn.symm]
      refine le_trans (card_le_one_iff.mpr ?_) (by decide : 1 ≤ 2)
      intro e f he' hf'
      obtain ⟨he', hz, hw⟩ := mem_filter.mp he'
      obtain ⟨hf', hz', hw'⟩ := mem_filter.mp hf'
      have h := (he e hz hw).trans (he f hz' hw').symm
      refine Prod.ext (by_contra fun hne ↦ ?_) h
      exact Set.disjoint_left.mp (sep hne) (mem_triples.mp he') (h.symm ▸ mem_triples.mp hf')

end LinearArboricity.Cycles.Nibble
