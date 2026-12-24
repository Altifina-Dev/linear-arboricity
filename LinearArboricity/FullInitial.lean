import LinearArboricity.FullInitialCover
import LinearArboricity.FullSocket

/-! Detach only prescribed edges outside the receiver. Every socket
occupies one position freed by its own edge at its chosen endpoint. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.FullInitial
open Sockets

universe u

variable {V : Type u} [Fintype V] {G H E : SimpleGraph V} {d q : ℕ}
    {σ : Spec V} {A : Finset (Finset V)}

theorem choose (hd : Cover.Large d) (hg : G.IsRegularOfDegree d) (hq : d = 2*q+1)
    (ha : ExteriorFamily A d) (he : E ≤ G) (hp : ∀ e ∈ E.edgeSet, σ.site e ∈ e) :
    ∃ B N X,
      let R := E \ (B ⊔ N)
      Cover.Initial G A d B N X ∧ Cover.Initial (G \ R) A d B N X ∧
        ∀ v, ((G \ R) \ (B ⊔ N)).degree v + (row σ R.edgeFinset v).card ≤ 2*q := by
  obtain ⟨B,N,X,hs,h⟩ := Cover.initial_interval hd hg ha
  have hr : (E \ (B ⊔ N)) ≤ G := sdiff_le.trans he
  have hh : B ⊔ N ≤ G \ (E \ (B ⊔ N)) := fun _ _ hxy => ⟨hs hxy,fun hx => hx.2 hxy⟩
  have hi := h G le_rfl hs
  refine ⟨B,N,X,hi,h (G \ (E \ (B ⊔ N))) sdiff_le hh,fun v => ?_⟩
  have hx : (G \ (E \ (B ⊔ N))).degree v + (E \ (B ⊔ N)).degree v = G.degree v := by
    have hh : (G \ (E \ (B ⊔ N))).neighborFinset v = G.neighborFinset v \ (E \ (B ⊔ N)).neighborFinset v :=
      by ext; simp
    rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree,
      ← card_neighborFinset_eq_degree,hh]
    exact card_sdiff_add_card_eq_card (fun _ hx =>
      (mem_neighborFinset _ _ _).mpr (hr ((mem_neighborFinset _ _ _).mp hx)))
  have hy : ((G \ (E \ (B ⊔ N))) \ (B ⊔ N)).degree v + (B ⊔ N).degree v = (G \ (E \ (B ⊔ N))).degree v := by
    have hf : ((G \ (E \ (B ⊔ N))) \ (B ⊔ N)).neighborFinset v =
        (G \ (E \ (B ⊔ N))).neighborFinset v \ (B ⊔ N).neighborFinset v :=
      by ext; simp
    rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree,
      ← card_neighborFinset_eq_degree,hf]
    exact card_sdiff_add_card_eq_card (fun _ hx =>
      (mem_neighborFinset _ _ _).mpr (hh ((mem_neighborFinset _ _ _).mp hx)))
  have hz : (row σ (E \ (B ⊔ N)).edgeFinset v).card ≤ (E \ (B ⊔ N)).degree v := by
    have hsite : ∀ e ∈ (E \ (B ⊔ N)).edgeSet, σ.site e ∈ e := fun _ he =>
      hp _ (edgeSet_mono (show (E \ (B ⊔ N)) ≤ E from sdiff_le) he)
    rw [← card_incidenceFinset_eq_degree,incidenceFinset_eq_filter]
    apply card_le_card
    intro e he
    obtain ⟨he,hv⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨he,hv ▸ hsite e (mem_edgeFinset.mp he)⟩
  have hb := hi.spanning v
  have := hg v
  omega

end LinearArboricity.FullInitial
