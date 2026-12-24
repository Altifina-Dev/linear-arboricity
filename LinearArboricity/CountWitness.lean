import LinearArboricity.CountEars
import LinearArboricity.WalkWeight

/-! Claim on the number of witnesses in §9.2.1. We fix the ambient graph
once and restrict the allowed edges at later stages. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Potential

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {U : Finset V}
    {x : V} {D : ℝ} {w : V → V → ℝ} {m s k g : ℕ}

noncomputable def through (G : SimpleGraph V) (x : V) (s g : ℕ) :=
  univ.filter fun r : Record V => x ∈ r.1 ∧ ∃ v, Witness G v s g r.1 r.2

theorem mem_through {r : Record V} :
    r ∈ through G x s g ↔ x ∈ r.1 ∧ ∃ v, Witness G v s g r.1 r.2 := by
  simp [through]

theorem through_sizes {r : Record V} (hr : r ∈ through G x s g) :
    s ≤ r.2.card ∧ r.2.card ≤ s*g := by
  obtain ⟨hx,v,h⟩ := mem_through.mp hr
  have := h.excess
  have := card_pos.mpr (show r.1.Nonempty from ⟨_,hx⟩)
  exact ⟨by omega,h.small⟩

theorem through_records :
    ((through G x s g).filter fun r => r.2.card = m) ⊆
      records G (Body.ball G x (2*g)) x s m := by
  intro r hr
  obtain ⟨h,hm⟩ := mem_filter.mp hr
  obtain ⟨hx,v,hw⟩ := mem_through.mp h
  refine mem_filter.mpr ⟨mem_univ _,hw.decompose hx,hm,?_⟩
  intro y hy
  obtain ⟨_,p,hp⟩ := mem_filter.mp (hw.radius hx)
  obtain ⟨_,q,hq⟩ := mem_filter.mp (hw.radius hy)
  exact mem_filter.mpr ⟨mem_univ _,p.reverse.append q,by
    rw [Walk.length_append,Walk.length_reverse]
    omega⟩

def Thin (G : SimpleGraph V) (x : V) (g : ℕ) (d L : ℝ) : Prop :=
  ∀ X ⊆ Body.ball G x (2*g), X.Nonempty → ∃ y ∈ X, (degIn G X y : ℝ) < d / L ^ 10

theorem count_witness {d L : ℝ} (hd : 0 ≤ d) (hl : 4 ≤ L)
    (hdeg : ∀ y, (G.degree y : ℝ) ≤ d) (ht : Thin G x g d L) (s m : ℕ) :
    (((through G x s g).filter fun r => r.2.card = m).card : ℝ) ≤
      ((m : ℝ)+1)^(3*s) * (d / L ^ 4)^m := by
  obtain ⟨h,hh,ho⟩ := sparse_orientation _ _ _ ht
  have hp : 0 < L := by linarith
  have hw := make_weights hp hdeg hh (fun y hy => (ho y hy).le) hd
  apply le_trans (Nat.cast_le.mpr (card_le_card through_records))
  apply le_trans (hw.count x s m)
  have he : 2 * (2*d/L^5) ≤ d/L^4 := by
    field_simp
    nlinarith
  gcongr

end LinearArboricity.Potential
