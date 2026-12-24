import LinearArboricity.CoverPool
import LinearArboricity.DenseForest

/-! Merging pairs of matchings by taking one of the two matchings on
each connected component. Each random bit affects at most two deficits. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cover

universe u v
variable {V : Type u} [Fintype V] {I : Type v} {G H : SimpleGraph V}
  {F : I × Bool → SimpleGraph V}

structure Pack (G : SimpleGraph V) (F : I → SimpleGraph V) : Prop where
  sub : ∀ i, F i ≤ G
  degree : ∀ i x, (F i).degree x ≤ 1
  unique : ∀ x i j, x ∉ (F i).support → x ∉ (F j).support → i = j

noncomputable def defects (F : I → SimpleGraph V) : Finset V :=
  univ.filter fun x => ∃ i, x ∉ (F i).support

@[simp] lemma mem_defects {F : I → SimpleGraph V} {x : V} :
    x ∈ defects F ↔ ∃ i, x ∉ (F i).support := by simp [defects]

lemma Pack.reindex {F : I → SimpleGraph V} (h : Pack G F) {K : Type*} (e : K ↪ I) :
    Pack G (F ∘ e) :=
  ⟨fun _ => h.sub _, fun _ => h.degree _, fun x _ _ hi hj => e.injective (h.unique x _ _ hi hj)⟩

lemma low_count (h : ∀ x, H.degree x ≤ 2) (c : H.ConnectedComponent) :
    (univ.filter fun x : c => H.degree x < 2).card ≤ 2 := by
  have he := c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← SimpleGraph.edgeFinset_card] at he
  have hs : ∑ x : c, H.degree x = 2 * c.toSimpleGraph.edgeFinset.card := by
    simp_rw [← Dense.degree_component c]
    exact c.toSimpleGraph.sum_degrees_eq_twice_card_edges
  let X := univ.filter fun x : c => H.degree x < 2
  have hx : X.card ≤ ∑ x : c, (2 - H.degree x) := by
    calc
      _ = ∑ _x ∈ X, 1 := by simp
      _ ≤ ∑ x ∈ X, (2 - H.degree x) := sum_le_sum fun x hx => by
        have := (mem_filter.mp hx).2
        omega
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  rw [sum_tsub_distrib univ (fun (x : c) _ => h x), hs, sum_const, card_univ, smul_eq_mul] at hx
  change X.card ≤ _
  omega

def both (F : I × Bool → SimpleGraph V) (i : I) := F (i, false) ⊔ F (i, true)

noncomputable def slot (F : I × Bool → SimpleGraph V) (i : I) (x : V) : I × Finset V :=
  (i, univ.filter fun y => (both F i).Reachable x y)

omit [Fintype V] in
lemma both_adj {i : I} {b : Bool} {x y : V} (h : (F (i,b)).Adj x y) :
    (both F i).Adj x y := by
  cases b
  · exact Or.inl h
  · exact Or.inr h

lemma slot_eq {i : I} {b : Bool} {x y : V} (h : (F (i,b)).Adj x y) :
    slot F i x = slot F i y := by
  unfold slot
  congr 1
  exact filter_congr fun _ _ => ⟨fun r => (both_adj h).reachable.symm.trans r,
    fun r => (both_adj h).reachable.trans r⟩

lemma both_degree (F : I × Bool → SimpleGraph V) (i : I) (x : V) :
    (both F i).degree x ≤ (F (i,false)).degree x + (F (i,true)).degree x := by
  have he : (both F i).neighborFinset x = (F (i,false)).neighborFinset x ∪
      (F (i,true)).neighborFinset x := by
    ext y
    simp [both]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he]
  exact card_union_le _ _

def merge (F : I × Bool → SimpleGraph V) (z : I × Finset V → Bool) (i : I) : SimpleGraph V where
  Adj x y := (F (i, z (slot F i x))).Adj x y
  symm x y h := by
    change (F (i, z (slot F i y))).Adj y x
    rw [← slot_eq h]
    exact h.symm
  loopless _ h := h.ne rfl

lemma merge_fiber (F : I × Bool → SimpleGraph V) (z : I × Finset V → Bool) (i : I) (x : V) :
    (merge F z i).neighborFinset x = (F (i, z (slot F i x))).neighborFinset x := by
  ext y
  simp [merge]

lemma Pack.merge (h : Pack G F) (z : I × Finset V → Bool) : Pack G (merge F z) := by
  refine ⟨fun i x _ h' => h.sub (i,z (slot F i x)) h', ?_, fun x i j hi hj => ?_⟩
  · intro i x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, merge_fiber]
    exact h.degree _ _
  · exact congrArg Prod.fst (h.unique x (i, z (slot F i x)) (j, z (slot F j x)) hi hj)

variable [Nonempty I]

/-- At each defective vertex, take the component of its unique missing class. -/
noncomputable def index (F : I × Bool → SimpleGraph V) (x : V) :=
  if h : x ∈ defects F then Classical.choose (mem_defects.mp h) else Classical.arbitrary _

noncomputable def input (F : I × Bool → SimpleGraph V) (x : V) := slot F (index F x).1 x

lemma Pack.index_eq (h : Pack G F) {x : V} {j : I × Bool} (hx : x ∉ (F j).support) :
    index F x = j := by
  have hd : x ∈ defects F := mem_defects.mpr ⟨j,hx⟩
  rw [index, dif_pos hd]
  exact h.unique x _ j (Classical.choose_spec (mem_defects.mp hd)) hx

lemma Pack.slot_low (h : Pack G F) {x : V} (hx : x ∈ defects F) :
    (both F (index F x).1).degree x < 2 := by
  obtain ⟨⟨i,b⟩, hn⟩ := mem_defects.mp hx
  rw [h.index_eq hn]
  have h0 := Nat.eq_zero_of_not_pos (mt ((F (i,b)).degree_pos_iff_mem_support x).mp hn)
  have he := both_degree F i x
  have h1 := h.degree (i,false) x
  have h2 := h.degree (i,true) x
  change (both F i).degree x < 2
  cases b <;> omega

lemma Pack.input_bound (h : Pack G F) (j : I × Finset V) :
    ((defects F).filter fun x => input F x = j).card ≤ 2 := by
  let X := (defects F).filter fun x => input F x = j
  by_cases hn : X.Nonempty
  · obtain ⟨x, _, he⟩ := (show ∃ x ∈ X, input F x = j from
      hn.imp fun _ hx => ⟨hx, (mem_filter.mp hx).2⟩)
    let c := (both F j.1).connectedComponentMk x
    have hh (y : V) (hy : y ∈ X) :
        y ∈ c.supp ∧ (both F j.1).degree y < 2 := by
      obtain ⟨hd, hj⟩ := mem_filter.mp hy
      have h1 : (index F y).1 = j.1 := congrArg Prod.fst hj
      have h2 : (index F x).1 = j.1 := congrArg Prod.fst he
      have hm : y ∈ (input F y).2 := mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.rfl⟩
      rw [hj, ← he] at hm
      have hr : (both F (index F x).1).Reachable x y := (mem_filter.mp hm).2
      rw [h2] at hr
      exact ⟨SimpleGraph.ConnectedComponent.sound hr.symm, h1 ▸ h.slot_low hd⟩
    have hdeg (y) : (both F j.1).degree y ≤ 2 :=
      (both_degree F _ _).trans (Nat.add_le_add (h.degree _ _) (h.degree _ _))
    let f : ↥X → ↥c := fun y => ⟨y.val, (hh y y.property).1⟩
    rw [← card_attach]
    refine le_trans (card_le_card_of_injOn f ?_ ?_) (low_count hdeg c)
    · exact fun y _ => mem_filter.mpr ⟨mem_univ _, (hh y y.property).2⟩
    · exact fun _ _ _ _ e => Subtype.ext (congrArg (fun z : ↥c => z.val) e)
  · change X.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    decide

end LinearArboricity.Cover
