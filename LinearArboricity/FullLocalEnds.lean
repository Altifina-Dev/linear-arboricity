import LinearArboricity.FullLocalRoute
import LinearArboricity.WaitingHubSize
import LinearArboricity.WaitingLinkWindow

/-! Tags at one hub and the total at free leaves of a fragment.
The same numerical bounds apply to a removed closed trail. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs Directions Sequence Scale

variable {V E A : Type*} {g : Ends E V} {c : Ends E Bool}
    {X Y S R F : Finset E} {r b m n k N d K : ℕ} {u v : V} {e : E} {s : E → Bool}
    {hub large : V → Prop} {a : E → Bool} {π : Continuation V A} {x : V → A}

private theorem degree_two (g : Ends E V) (X : Finset E) (v : V) :
    degree g X v ≤ 2*X.card := by
  have hh (e) (_ : e ∈ X) : inc g e v ≤ 2 := by unfold inc; split_ifs <;> decide
  simpa [mul_comm] using sum_le_sum hh

theorem PathPieces.degree_le (hr : 2 ≤ r)
    (p : PathPieces (graph g (ordinary g R r)) (Y ∩ ordinary g R r) (endpoints g)
      π x large N k) (v : V) :
    degree g Y v ≤ 2*((Y \ ordinary g R r).card + k*2) := by
  obtain ⟨B,hB,hu,_,hp⟩ := p
  let T := Y.filter fun e ↦ v ∈ endpoints g e
  have hd : degree g Y v ≤ 2*T.card := by
    have he : degree g Y v = degree g T v := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro e he hn
      have hh : v ∉ endpoints g e := fun h ↦ hn (mem_filter.mpr ⟨he,h⟩)
      simp only [endpoints,Sym2.mem_iff,not_or] at hh
      simp [inc,Ne.symm hh.1,Ne.symm hh.2]
    rw [he]
    exact degree_two _ _ _
  let U := T ∩ ordinary g R r
  have cover : U ⊆ B.biUnion (fun D ↦ D.filter fun e ↦ v ∈ endpoints g e) := by
    intro e he
    obtain ⟨he,ho⟩ := mem_inter.mp he
    obtain ⟨he,hv⟩ := mem_filter.mp he
    obtain ⟨D,hD,he⟩ := mem_biUnion.mp (show e ∈ B.biUnion id from hu.symm ▸ mem_inter.mpr ⟨he,ho⟩)
    exact mem_biUnion.mpr ⟨D,hD,mem_filter.mpr ⟨he,hv⟩⟩
  have bound (D) (hD : D ∈ B) :
      (D.filter fun e ↦ v ∈ endpoints g e).card ≤ 2 := by
    obtain ⟨P,_,_,hh⟩ := hp D hD
    obtain ⟨Z,hZ,hz⟩ := at_vertex P v
    have hs : D ⊆ ordinary g R r := by
      intro e he
      have hy : e ∈ B.biUnion id := mem_biUnion.mpr ⟨D,hD,he⟩
      rw [hu] at hy
      exact (mem_inter.mp hy).2
    refine le_trans (card_le_card_of_injOn (endpoints g) ?_ ?_) hZ
    · intro e he
      obtain ⟨he,hv⟩ := mem_filter.mp he
      exact hz _ ((hh _).mpr (mem_image_of_mem _ he)) hv
    · exact (simple hr).mono (fun e he ↦ hs (mem_filter.mp he).1)
  have hc : U.card ≤ k*2 := by
    refine (card_le_card cover).trans (card_biUnion_le.trans ((sum_le_sum bound).trans ?_))
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hB
  have hs : T ⊆ (Y \ ordinary g R r) ∪ U := by
    intro e he
    by_cases ho : e ∈ ordinary g R r
    · exact mem_union_right _ (mem_inter.mpr ⟨he,ho⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_filter.mp he).1,ho⟩)
  exact hd.trans (Nat.mul_le_mul_left _
    ((card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl hc))))

noncomputable def leaves (g : Ends E V) (X : Finset E) (hub : V → Prop) :=
  (X ×ˢ (univ : Finset Bool)).filter fun e ↦ ¬hub (tail g e)

theorem zone_leaves (h : ∀ v, hub v → ∑ e ∈ S, contribution g c v e (s e) = 0)
    (z : V → (from_signs g c S s hub h).Choice) (T : Finset (Link h)) (e : E) :
    (leaves g (zone (incidence h z).adj T e) hub).card ≤ 2 := by
  refine le_trans (card_le_card ?_) ((incidence h z).free_ends T e)
  intro k hk
  obtain ⟨hk,hn⟩ := mem_filter.mp hk
  refine mem_sdiff.mpr ⟨hk,?_⟩
  intro hu
  obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp hu
  apply hn
  change hub (tail g (port h z j b))
  rw [port_tail]
  exact hub_link h j

theorem removed_bounds (hd : Transfer.Large K d) {Q : E → Finset E} {t : E → Bool}
    (hs : StripLabels g c X (blockSize d 100^2) Q t) (hx : X ⊆ S)
    (hf : ∀ v, ¬hub v → degree g S v ≤ 1) (he : e ∈ X) :
    let Y := X.filter fun f ↦ Q f = Q e
    (∀ v, (degree g Y v : ℝ) ≤ L2 d ^ 600) ∧ (leaves g Y hub).card ≤ 2 := by
  intro Y
  have hy : Y ⊆ Q e := by
    intro f hh
    obtain ⟨hf,hh⟩ := mem_filter.mp hh
    rw [← hh]
    exact hs.mem _ hf
  refine ⟨fun v ↦ ?_,?_⟩
  · have hh := (degree_two g Y v).trans (Nat.mul_le_mul_left 2
      ((card_le_card hy).trans (hs.small _ he)))
    have hu := Nat.cast_le (α := ℝ) |>.mpr hh
    push_cast at hu
    exact hu.trans (le_trans (by linarith only [Nat.cast_nonneg (α := ℝ) (blockSize d 50)])
      (links_tag hd))
  · have hn : leaves g Y hub = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
      obtain ⟨hw,hh⟩ := mem_filter.mp hw
      exact hh (remove_hub hs hx hf (mem_filter.mp (mem_product.mp hw).1).1 _)
    simp [hn]

end LinearArboricity.Terminal.Links
