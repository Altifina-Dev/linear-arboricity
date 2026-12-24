import LinearArboricity.WaitingTransferApply
import LinearArboricity.ChoiceJoin
import LinearArboricity.ReservationGraph

/-! A transfer enlarges the linear forest and closes the two matching
components incident to each transferred edge. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Transfer
open Cycles

universe u

variable {V : Type u} [Fintype V] {I : Type*}
    {G M H : SimpleGraph V} {d : ℕ} {P : Finset (Sym2 V)}
    {ψ : I → ↥P → ℝ} {T : Finset (Finset V)} {B : Finset ↥P} {X : Finset V}

structure Receiver (G H M : SimpleGraph V) (X : Finset V) : Prop where
  sub : H ⊔ M ≤ G
  linear : IsLinearForest (H ⊔ M)
  spanning : ∀ x, 1 ≤ (H ⊔ M).degree x
  separate : Disjoint H.support M.support
  matching : ∀ x, M.degree x ≤ 1
  clear : ∀ x, x ∈ M.support ↔ x ∉ X

lemma receiver_initial {A : Finset (Finset V)} (h : Cover.Initial G A d H M X) :
    Receiver G H M X :=
  ⟨h.sub, h.linear, h.spanning, h.separate, h.matching, h.clear⟩

def pick (B : Finset ↥P) (e : ↥B) : Sym2 V := e.val.val

lemma Eligible.diag (h : Eligible G M P d) (B : Finset ↥P) (e : ↥B) :
    ¬ (pick B e).IsDiag := G.not_isDiag_of_mem_edgeSet (h.sub _ e.val.property)

lemma Eligible.closed (h : Eligible G M P d) {x y : V} (ha : M.Adj x y)
    (hx : x ∈ blocked M B) : y ∈ blocked M B := by
  obtain ⟨e, he, hx⟩ := mem_biUnion.mp hx
  obtain ⟨v, hv, hu⟩ := mem_biUnion.mp hx
  refine mem_biUnion.mpr ⟨e, he, mem_biUnion.mpr ⟨v, hv, ?_⟩⟩
  rcases mem_insert.mp hu with rfl | hv'
  · exact mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr ha)
  · have hb := ((mem_neighborFinset _ _ _).mp hv').symm
    have heq : y = v := card_le_one.mp (h.matching x)
      _ ((mem_neighborFinset _ _ _).mpr ha) _ ((mem_neighborFinset _ _ _).mpr hb)
    exact heq.symm ▸ mem_insert_self _ _

lemma Eligible.clean_blocked (h : Eligible G M P d) {x : V} (hx : x ∈ blocked M B) :
    x ∈ M.support := by
  obtain ⟨e, _, hx⟩ := mem_biUnion.mp hx
  obtain ⟨v, hv, hu⟩ := mem_biUnion.mp hx
  rcases mem_insert.mp hu with rfl | hv'
  · exact h.clean _ e.property _ (Sym2.mem_toFinset.mp hv)
  · exact ⟨v, ((mem_neighborFinset _ _ _).mp hv').symm⟩

lemma touched {e : ↥B} {x : V} (hx : x ∈ pick B e) : x ∈ blocked M B :=
  mem_biUnion.mpr ⟨e.val, e.property, mem_biUnion.mpr
    ⟨x, Sym2.mem_toFinset.mpr hx, mem_insert_self _ _⟩⟩

lemma Round.linear (a : Round G M P ψ T d B) (h : Eligible G M P d)
    (r : Receiver G H M X) : IsLinearForest (M ⊔ joins H (pick B) univ) := by
  refine joins_forest h.matching (sup_comm H M ▸ r.linear) _ (h.diag B)
    (fun e => h.free _ e.val.property) ?_ ?_ _
  · intro e x hx y hy z hz
    refine Set.disjoint_left.mp r.separate ⟨z, hz⟩ ?_
    rcases hy with rfl | hy
    · exact h.clean _ e.val.property _ hx
    · exact ⟨x, hy.symm⟩
  · intro e f hef ht
    obtain ⟨x, hx, y, hy, ha⟩ := ht
    refine hef (Subtype.ext (a.separate e.val e.property f.val f.property
      (mem_near.mpr ⟨x, hx, y, hy, ?_⟩)).symm)
    rcases ha with rfl | ha
    · exact mem_filter.mpr ⟨mem_univ _, .nil, by simp⟩
    · have hag : G.Adj x y := r.sub (Or.inr ha)
      exact mem_filter.mpr ⟨mem_univ _, .cons hag .nil, by simp [r0]⟩

noncomputable def remain (M : SimpleGraph V) (B : Finset ↥P) :=
  keep M (· ∉ blocked M B)

noncomputable def enlarge (H M : SimpleGraph V) (B : Finset ↥P) :=
  keep M (· ∈ blocked M B) ⊔ joins H (pick B) univ

lemma Eligible.expand (h : Eligible G M P d) (H : SimpleGraph V) (B : Finset ↥P) :
    enlarge H M B ⊔ remain M B = M ⊔ joins H (pick B) univ := by
  ext x y
  simp only [enlarge, remain, sup_adj]
  constructor
  · rintro ((hh | hh) | hh)
    · exact .inl hh.1
    · exact .inr hh
    · exact .inl hh.1
  · rintro (hh | hh)
    · by_cases hx : x ∈ blocked M B
      · exact .inl (.inl ⟨hh, hx, h.closed hh hx⟩)
      · exact .inr ⟨hh, hx, fun hy => hx (h.closed hh.symm hy)⟩
    · exact .inl (.inr hh)

theorem Round.receive (a : Round G M P ψ T d B) (h : Eligible G M P d)
    (r : Receiver G H M X) :
    Receiver G (enlarge H M B) (remain M B) (X ∪ blocked M B) := by
  have he := h.expand H B
  have hl : H ⊔ M ≤ enlarge H M B ⊔ remain M B := by
    rw [he]
    exact sup_le (le_sup_left.trans le_sup_right) le_sup_left
  refine ⟨?_, he.symm ▸ a.linear h r, fun x => (r.spanning x).trans (degree_le_of_le hl), ?_,
    fun x => le_trans (degree_le_of_le (keep_le M (· ∉ blocked M B))) (r.matching x), ?_⟩
  · rw [he]
    intro x y hxy
    rcases hxy with hm | hh
    · exact r.sub (Or.inr hm)
    · rcases (mem_joins (e := s(x,y)) (B := H) (S := univ) (h.diag B)).mp hh with hh | ⟨e, _, he⟩
      · exact r.sub (Or.inl hh)
      · exact (mem_edgeSet _).mp (he ▸ (show pick B e ∈ G.edgeSet from h.sub _ e.val.property))
  · refine Set.disjoint_left.mpr ?_
    rintro x ⟨y, hy⟩ ⟨z, hz⟩
    rcases hy with hy | hy
    · exact hz.2.1 hy.2.1
    · rcases (mem_joins (e := s(x,y)) (B := H) (S := univ) (h.diag B)).mp hy with hh | ⟨e, _, he⟩
      · exact Set.disjoint_left.mp r.separate ⟨y, hh⟩ ⟨z, hz.1⟩
      · exact hz.2.1 (touched (e := e) (he.symm ▸ Sym2.mem_mk_left _ _))
  · intro x
    rw [mem_union, not_or]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨(r.clear x).mp ⟨y, hy.1⟩, hy.2.1⟩
    · rintro ⟨hx, hx'⟩
      obtain ⟨y, hy⟩ := (r.clear x).mpr hx
      exact ⟨y, hy, hx', fun hy' => hx' (h.closed hy.symm hy')⟩

end LinearArboricity.Transfer
