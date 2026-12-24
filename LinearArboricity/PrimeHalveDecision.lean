import LinearArboricity.SignDecision

/-! A permitted vertex is needed only in components of negative sign.
The charge for an isolated loop is then incurred only at a free vertex. -/

open Finset
open scoped Classical

namespace LinearArboricity.Signs

universe u v
variable {E : Type u} {V : Type v} [Fintype V] {S T D : Finset E}
    {x y : V} {e f : E} {i j : Bool}
    {g : Ends E V} {c : Ends E Bool}

attribute [local instance 2500] sumDec

omit [Fintype V] in
theorem close_negative (hc : ConnectedAt g S x) (he : EvenAt g S)
    (c : Ends E Bool) : ∃ (T : Finset V), T ⊆ {x} ∧ (∏ e ∈ S, factor c e = 1 → T = ∅) ∧
      ∃ cs, Pieces (loops g) (both V c) (S.disjSum T) cs := by
  let T : Finset V := if ∏ e ∈ S, factor c e = 1 then ∅ else {x}
  have ht : T ⊆ {x} := by unfold T; split <;> simp
  have ha : ConnectedAt (loops g) (S.disjSum T) x := by
    intro W hx hw
    have hh := hc W hx (fun e he b => hw (.inl e) (by simpa using he) b)
    rintro (e|y) hy b
    · exact hh e (by simpa using hy) b
    · have he : y = x := mem_singleton.mp (ht (by simpa using hy))
      exact he.symm ▸ hx
  have hb : EvenAt (loops g) (S.disjSum T) := by
    intro y
    obtain ⟨k,hk⟩ := he y
    unfold degree at *
    rw [sum_disjSum]
    by_cases h : ∏ e ∈ S, factor c e = 1
    · exact ⟨k,by simpa [T,h,loops,inc] using hk⟩
    by_cases hh : x = y
    · subst y
      refine ⟨k+1,?_⟩
      simp [T,h,inc,loops] at hk ⊢
      omega
    · exact ⟨k,by simpa [T,h,inc,loops,hh] using hk⟩
  refine ⟨T,ht,fun h => if_pos h,positive_pieces ha hb ?_⟩
  rw [prod_disjSum]
  change (∏ e ∈ S, factor c e) * (∏ v ∈ T, factor (both V c) (.inr v)) = 1
  have hh (v : V) : factor (both V c) (.inr v) = -1 := by rfl
  rcases factor_cases c S with h|h <;> simp [T,h,hh]

theorem close_partial (he : EvenAt g S) (c : Ends E Bool) (P : V → Prop)
    (hp : ∀ T ∈ components g S, ∃ x, Incident g T x ∧ (∏ e ∈ T, factor c e ≠ 1 → P x))
    (F : Finset (Finset E)) (hf : F ⊆ components g S) :
    ∃ B : Finset V, (∀ x ∈ B, (∃ T ∈ F, Incident g T x) ∧ P x) ∧
      ∃ cs, Pieces (loops g) (both V c) ((F.biUnion id).disjSum B) cs := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅,by simp,[],by constructor <;> simp [project]⟩
  | @insert D F hn ih =>
    obtain ⟨B,hB,cs,hs⟩ := ih ((subset_insert _ _).trans hf)
    have hd := hf (mem_insert_self D F)
    obtain ⟨x,hx,hpx⟩ := hp D hd
    have hh := mem_components.mp hd
    obtain ⟨A,hA,hpA,ds,ht⟩ := close_negative (hh.reaches x hx) (hh.even he) c
    have hn' {T} (hT : T ∈ F) {v} (hD : Incident g D v) (hv : Incident g T v) : False := by
      have hh' := mem_components.mp (hf (mem_insert_of_mem hT))
      exact hn ((hh.unique hh' hD hv).symm ▸ hT)
    refine ⟨A ∪ B,?_,ds ++ cs,?_⟩
    · intro v hv
      rcases mem_union.mp hv with ha|hb
      · obtain rfl := mem_singleton.mp (hA ha)
        exact ⟨⟨D,mem_insert_self _ _,hx⟩,hpx (fun h => by rw [hpA h] at ha; contradiction)⟩
      · obtain ⟨⟨T,hT,ht'⟩,hp'⟩ := hB v hb
        exact ⟨⟨T,mem_insert_of_mem hT,ht'⟩,hp'⟩
    have hu : ((insert D F).biUnion id).disjSum (A ∪ B) =
        D.disjSum A ∪ (F.biUnion id).disjSum B := by
      ext z
      cases z <;> simp
    rw [hu]
    apply ht.append hs
    apply disjoint_left.mpr
    rintro (e|y) ha hb
    · simp only [inl_mem_disjSum,mem_biUnion,id_eq] at ha hb
      obtain ⟨T,hT,ht'⟩ := hb
      exact hn' hT ⟨e,ha,false,rfl⟩ ⟨e,ht',false,rfl⟩
    · have hy : y = x := mem_singleton.mp (hA (by simpa using ha))
      subst y
      obtain ⟨⟨T,hT,ht'⟩,_⟩ := hB x (by simpa using hb)
      exact hn' hT hx ht'

theorem close_permitted (he : EvenAt g S) (c : Ends E Bool) (P : V → Prop)
    (hp : ∀ T ∈ components g S, ∃ x, Incident g T x ∧ (∏ e ∈ T, factor c e ≠ 1 → P x)) :
    ∃ B : Finset V, (∀ x ∈ B, P x) ∧
      ∃ cs, Pieces (loops g) (both V c) (S.disjSum B) cs := by
  obtain ⟨B,hB,cs,hs⟩ := close_partial he c P hp _ (Subset.refl _)
  have heq : (components g S).biUnion id = S := by
    ext e
    simp only [mem_biUnion,id_eq]
    exact ⟨fun ⟨T,hT,he⟩ => (mem_components.mp hT).inside he,has_component g⟩
  rw [heq] at hs
  exact ⟨B,fun x hx => (hB x hx).2,cs,hs⟩

end LinearArboricity.Signs

namespace LinearArboricity.Fragments
open Signs

universe u v w z

variable {E : Type u} {V : Type v} {J : Type w} {I : Type z}
    {S : Finset E} {g : Ends E V} {c : Ends E Bool}
    {m : ℕ} {hub : V → Option J} {name : E → I}

theorem decide_permitted [Fintype J] [Fintype V] (he : EvenAt g S) (c : Ends E Bool)
    (hub : V → Option J) (P : V → Prop) (hm : 0 < m)
    (hp : ∀ T ∈ components g S, ∃ x, Incident g T x ∧ (∏ e ∈ T, factor c e ≠ 1 → P x)) :
    ∃ (name : E → Signed (E ⊕ V)), ∃ bit, Decision g c S hub P m name bit := by
  obtain ⟨B,hB,L,hL⟩ := close_permitted he c P hp
  obtain ⟨C,n,t,h⟩ := signal_choice hL hub hm
  let i : E ↪ E ⊕ V := ⟨Sum.inl,Sum.inl_injective⟩
  have hh : Influence g S hub m (n ∘ i) := h.control.pull i id
    (by intro e he; exact inl_mem_disjSum.mpr he) (by intros; rfl) (by intros; rfl)
  let a := fun x v => ∑ e ∈ S, contribution g c v e (readBit (n ∘ i) (t ∘ i) x e)
  let b := fun x v => ∑ e ∈ S.disjSum B, contribution (loops g) (both V c) v e (readBit n t x e)
  have heq (x v) : b x v = a x v + if v ∈ B then
      2 * value (readBit n t x (.inr v)) else 0 := loop_contribution c g v B (readBit n t x) S
  refine ⟨_,t ∘ i,hh,?_,?_,?_⟩
  · intro u hu e he f hf h'
    have hc : ∀ a ∈ S.disjSum B, u (loops g a false) = u (loops g a true) := by
      rintro (a|a) ha
      · exact hu a (inl_mem_disjSum.mp ha)
      · rfl
    exact h.group_id u hc _ (inl_mem_disjSum.mpr he) _ (inl_mem_disjSum.mpr hf) h'
  · intro x v hv hp'
    have hz : b x v = 0 := h.exact x v hv
    rw [heq,if_neg (fun hv' => hp' (hB v hv')),add_zero] at hz
    exact hz
  · intro x j T ht U hu
    have hc : ∀ e ∈ S.disjSum B, ∀ b, hub (loops g e b) = some j → e ∈ T.disjSum U := by
      rintro (e|v) he d hd
      · exact inl_mem_disjSum.mpr (ht e (inl_mem_disjSum.mp he) d hd)
      · exact inr_mem_disjSum.mpr ((hu v).mp hd)
    have hs := h.group x j _ hc U (fun v => (hu v).mpr)
    rw [card_disjSum,Nat.cast_add] at hs
    have hi (v : V) : |a x v| ≤ |b x v| + (if P v then 2 else 0) := by
      rw [heq]
      simp only [abs_eq_max_neg]
      by_cases hv : v ∈ B
      · rw [if_pos hv,if_pos (hB v hv)]
        cases hh : readBit n t x (.inr v) <;> unfold value <;> simp only [Bool.false_eq_true,
          ↓reduceIte] <;> omega
      · rw [if_neg hv,add_zero]
        split <;> omega
    apply (sum_le_sum (s := U) (fun v _ => hi v)).trans
    rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_comm _ (2 : ℤ),mul_add]
    exact add_le_add hs le_rfl

end LinearArboricity.Fragments
