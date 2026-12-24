import LinearArboricity.WaitingTrialSigns

/-! Claim on permission for a defect at cost two. The component
is taken before adding the two auxiliary edges at every permitted hub. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project.Input
open Signs Splitting Links

variable {V U I : Type*} [Fintype V] [Fintype I] [Fintype U]
    {G : SimpleGraph V} {T K : Finset V} {p : V → V → Bool}
    {Q : Finset (Option U)} {D : Input V I U} {z : Point V U}

theorem permit (h : D.Full G T p) (he : Exposed G T p) (hk : K ⊆ T)
    (hp : D.Permitted G T K p Q) (hd : D.Equal ∅)
    (hz : ¬ D.linked G K p ∅ z (.inr none))
    (hn : ∏ e ∈ piece (D.ends G K p ∅) univ z, factor (D.signs G ∅) e = -1) :
    ∃ u, some u ∈ Q ∧ D.linked G K p ∅ z (.inr (some u)) := by
  let X := fun u ↦ D.linked G K p ∅ z (.inr u)
  have link (e : ↥T) (b : Bool) :
      D.linked G K p ∅ z (.inl (site K (e.val,b))) ↔ X (D.trial G T p e b) := by
    have hm := merge hk ∅ (representative h he e b)
    exact ⟨fun h ↦ h.trans hm,fun h ↦ h.trans hm.symm⟩
  have hc : ∀ e : ↥T, e.val ∉ K → OnSide (D.trial G T p) X e := by
    intro e hn
    rw [OnSide,← link,← link]
    simp [site,hn]
  have cut : ∃ e, ¬OnSide (D.trial G T p) X e := by
    by_contra! hboth
    have fourfold :
        4 ∣ ∑ y ∈ ports V U, degree (D.ends G K p ∅) (piece (D.ends G K p ∅) univ z) y := by
      rw [ports,sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h),Fintype.sum_prod_type]
      refine dvd_sum fun v _ ↦ ?_
      rw [Fintype.sum_bool,piece_degree,piece_degree,degree_slot,degree_slot,
        h.mono hk,h.mono hk]
      by_cases hv : v ∈ K
      · have hh := hboth ⟨v,hk hv⟩
        rw [OnSide,← link,← link] at hh
        simp only [site,if_pos hv,linked] at hh
        simp only [slots,if_pos hv,hh]
        split <;> decide
      · simp [slots,hv]
        split <;> decide
    obtain ⟨n,hs⟩ := fourfold
    rw [(closed hd hz).parity,hs,show 4*n/2 = 2*n by omega,pow_mul] at hn
    norm_num at hn
  obtain ⟨u,hu,hu'⟩ := hp X hc cut
  cases u with
  | none => exact (hz hu').elim
  | some u => exact ⟨u,hu,hu'⟩

end LinearArboricity.Terminal.Project.Input
