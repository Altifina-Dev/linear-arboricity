import LinearArboricity.WaitingTrialClosed

/-! Every collapsed trial system admits signs satisfying all
slot equations and the equations at all constrained hubs. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project.Input
open Signs Splitting Links

variable {V U I : Type*} [Fintype V] [Fintype I] [Fintype U]
    {G : SimpleGraph V} {T K : Finset V} {p : V → V → Bool}
    {Q : Finset (Option U)} {D : Input V I U} {z : Point V U}

lemma four (h : D.Full G T p) (he : Exposed G T p) (hk : K ⊆ T)
    (hp : D.Permitted G T K p Q) (hz : ¬ D.linked G K p Q z (.inr none)) :
    4 ∣ ∑ y ∈ ports V U, degree (D.ends G K p Q) (piece (D.ends G K p Q) univ z) y := by
  rw [ports,sum_image (fun _ _ _ _ h => Sum.inl.inj h),Fintype.sum_prod_type]
  refine dvd_sum fun v _ => ?_
  rw [Fintype.sum_bool,piece_degree,piece_degree,degree_slot,degree_slot,
    h.mono hk,h.mono hk]
  by_cases hv : v ∈ K
  · have hh := same_parts h he hk hp hz hv
    unfold linked at hh
    simp only [slots,if_pos hv,hh]
    split <;> decide
  · simp [slots,hv]
    split <;> decide

def Solution (D : Input V I U) (G : SimpleGraph V) (K : Finset V) (p : V → V → Bool)
    (Q : Finset (Option U)) (x : Edge G I Q → Bool) :=
  ∀ y, y ≠ .inr none →
    ∑ e, contribution (D.ends G K p Q) (D.signs G Q) y e (x e) = 0

theorem solve (h : D.Full G T p) (he : Exposed G T p) (hk : K ⊆ T)
    (hp : D.Permitted G T K p Q) (hd : D.Equal Q) :
    ∃ x, D.Solution G K p Q x := by
  refine component_signs (g := D.ends G K p Q) (c := D.signs G Q) (S := univ)
    (P := fun y => y = .inr none) ?_ ?_
  · rintro (a|(_|u)) hy
    · rw [degree_slot,h.mono hk]
      unfold slots
      split
      · decide
      · split <;> decide
    · exact False.elim (hy rfl)
    · exact hd.even _ _ _ _
  · intro v hv
    have hz : ¬D.linked G K p Q v (.inr none) := fun h => hv _ h rfl
    obtain ⟨n,hn⟩ := four h he hk hp hz
    rw [(closed hd hz).parity, hn, show 4*n/2 = 2*n by omega,pow_mul]
    norm_num

end LinearArboricity.Terminal.Project.Input
