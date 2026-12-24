import LinearArboricity.CoarseTags

/-! No change in the receiver at vertices which are still free.
The final matching is a submatching of the initial matching. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Potential

universe u v
variable {V : Type u} [Fintype V] {C : Type v} [Fintype C]
    {G H : SimpleGraph V} {U X : Finset V} {o : V → V → Bool}
    {T E Y M : Finset (Sym2 V)} {c : V → V → C} {e : Sym2 V}
    {i j : Bool} {x y : V} {k d K : ℕ}

variable {b : Sym2 V → Bool} {α : ℝ} {f : Sym2 V → ℝ} {p : C}

variable {P : Finset (Sym2 V)} {B : Finset ↥P} {a : V → V → ℕ}
    {m : ℝ} {g l : ℕ} {cost : Bool → ℕ}

open Transfer Protect Signs Scale

variable {L N : SimpleGraph V} {J : Type*} [Fintype J] {μ : J → V → ℝ} {w : J → ℝ}
    {r : V → ℕ} {u : ℕ} {Z : Bool → Finset (Sym2 V)}

variable {ks : List ℕ} {s : ℕ} {cat : Finset V → V → V → C}

variable {A : Finset (SimpleGraph V)} {D W : SimpleGraph V} {v : V}
    {junk : Finset V → V → V → Bool × Bool}

variable {L' N' : SimpleGraph V} {X' : Finset V} {R : Finset (Sym2 V)}
    {F : Fin ks.length → Finset (Sym2 V)}

omit [Fintype C] [Fintype J] in
theorem History.units (h : History G H U d m a o cat μ w L N X l k ks s T E L' N' X' R F)
    (hn : ∀ x, N.degree x ≤ 1) (hx : x ∉ X') (ha : N.Adj x y) :
    N'.Adj x y ∧ y ∉ X' := by
  obtain ⟨hr,_,hsub,_⟩ := h.final
  obtain ⟨z,hz⟩ := (hr.clear x).mpr hx
  have he : y = z := card_le_one.mp (hn x) _
    ((mem_neighborFinset _ _ _).mpr ha) _ ((mem_neighborFinset _ _ _).mpr (hsub hz))
  subst z
  exact ⟨hz,(hr.clear y).mp ⟨x,hz.symm⟩⟩

omit [Fintype C] [Fintype J] in
theorem History.unchanged (h : History G H U d m a o cat μ w L N X l k ks s T E L' N' X' R F)
    (hx : x ∉ X') : (L' ⊔ N').Adj x y ↔ (L ⊔ N).Adj x y := by
  obtain ⟨hr,_,hsub,le⟩ := h.final
  refine ⟨?_,fun ha => le ha⟩
  rintro (ha|ha)
  · exact (Set.disjoint_left.mp hr.separate ⟨y,ha⟩ ((hr.clear x).mpr hx)).elim
  · exact Or.inr (hsub ha)

omit [Fintype C] [Fintype J] in
theorem RecordDivision.added (h : RecordDivision G H L N X U T E o a d k u l m c μ w P B Z)
    (e : Sym2 V) :
    e ∈ (enlarge L N B ⊔ remain N B).edgeSet ↔
      e ∈ (L ⊔ N).edgeSet ∨ e ∈ B.image Subtype.val := by
  rw [h.eligible.expand L B,edgeSet_sup,Set.mem_union,
    Cycles.mem_joins (h.eligible.diag B),edgeSet_sup,Set.mem_union]
  have he : (∃ i : ↥B, i ∈ univ ∧ pick B i = e) ↔ e ∈ B.image Subtype.val := by
    constructor
    · rintro ⟨i,_,hi⟩
      exact mem_image.mpr ⟨i.val,i.property,hi⟩
    · intro he
      obtain ⟨i,hi,he⟩ := mem_image.mp he
      exact ⟨⟨i,hi⟩,mem_univ _,he⟩
  rw [he]
  tauto

omit [Fintype C] [Fintype J] in
theorem RecordDivision.disjoint (h : RecordDivision G H L N X U T E o a d k u l m c μ w P B Z)
    (ht : ∀ e ∈ T, e ∉ (L ⊔ N).edgeSet) (j : Bool) :
    ∀ e ∈ Z j, e ∉ (enlarge L N B ⊔ remain N B).edgeSet := by
  intro e he
  obtain ⟨he',hm⟩ := mem_sdiff.mp ((h.counts j).subset he)
  rw [h.added]
  exact not_or.mpr ⟨ht e he',hm⟩

noncomputable def tick (p : Prop) := if p then 1 else (0 : ℕ)

omit [Fintype C] [Fintype J] in
theorem RecordDivision.account (h : RecordDivision G H L N X U T E o a d k u l m c μ w P B Z)
    (ht : ∀ e ∈ T, e ∉ (L ⊔ N).edgeSet) (hs : E ⊆ T) (e : Sym2 V) :
    tick (e ∈ (L ⊔ N).edgeSet) + tick (e ∈ T) =
      tick (e ∈ (enlarge L N B ⊔ remain N B).edgeSet) +
        tick (e ∈ Z true) + tick (e ∈ Z false) := by
  rw [h.added]
  have he : e ∈ B.image Subtype.val → e ∈ T := by
    intro he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact hs (h.kernel i.property)
  have hc := h.divide e true
  have hc' := h.divide e false
  simp only [mem_sdiff,Bool.not_false,Bool.not_true] at hc hc'
  by_cases hm : e ∈ B.image Subtype.val
  · have hn := ht e (he hm)
    have hu : e ∉ Z true := fun h => (hc.mp h).1.2 hm
    have hv : e ∉ Z false := fun h => (hc'.mp h).1.2 hm
    simpa [tick,hm,hu,hv,he hm] using hn
  by_cases hz : e ∈ Z true
  · have hn := (hc.mp hz).2
    simp [tick,hm,hz,hn,(hc.mp hz).1.1]
  · have hv : e ∈ Z false ↔ e ∈ T := by simpa [hz,hm] using hc'
    simp [tick,hm,hz,hv]

omit [Fintype C] [Fintype J] in
theorem History.account (h : History G H U d m a o cat μ w L N X l k ks s T E L' N' X' R F)
    (ht : ∀ e ∈ T, e ∉ (L ⊔ N).edgeSet) (e : Sym2 V) :
    tick (e ∈ (L ⊔ N).edgeSet) + tick (e ∈ T) =
      tick (e ∈ (L' ⊔ N').edgeSet) + tick (e ∈ R) + ∑ i, tick (e ∈ F i) := by
  induction h with
  | stop => simp
  | @step L N X l k u ks s T E P B Y L' N' X' R F _ br _ div _ _ ih =>
    rw [div.account ht br.set]
    have hh := ih (div.disjoint ht false)
    have hc := cons_total (Y true) F (fun Q => tick (e ∈ Q))
    refine Eq.trans ?_ (congrArg (tick (e ∈ (L' ⊔ N').edgeSet) + tick (e ∈ R) + ·) hc.symm)
    exact (by rw [add_right_comm,hh,add_assoc,add_comm (∑ i, tick (e ∈ F i))]
      : tick (e ∈ (enlarge L N B ⊔ remain N B).edgeSet) + tick (e ∈ Y true) + tick (e ∈ Y false) =
        tick (e ∈ (L' ⊔ N').edgeSet) + tick (e ∈ R) +
          (tick (e ∈ Y true) + ∑ i, tick (e ∈ F i)))

end LinearArboricity.Splitting
