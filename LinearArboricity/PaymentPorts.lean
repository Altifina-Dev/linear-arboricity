import LinearArboricity.PaymentRun
import LinearArboricity.CutTransferPortsAfter
import LinearArboricity.CutTransferFirst

/-! Edges in the original pool from the pairing of the surviving ports.
Unique directed occurrences ensure exact degrees, even with repeated
vertices in the list of port locations. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Cycles Cycles.StageRanks Cut Cut.Draw Cut.Join Waiting

universe u

variable {V Y I : Type u} [Fintype V] [Fintype Y] [Fintype I] {k n : ℕ}
    {R : I → Fin k → Y → Finset V} {T : I → Payment.Task Y k} {D : I → SimpleGraph Y}
    {B : Finset (Nibble.Link V n)} {A F : ∀ c, Port B R c → Port B R c}

namespace Ports

variable (h : Replacement A F (labelOf B R) (sideOf T B R) (siteOf B R) D)

def second (i : I) (c : Fin k) : SimpleGraph Y where
  Adj u v := ∃ x : Port B R c, labelOf B R c x = i ∧ siteOf B R c x = u ∧
    siteOf B R c (F c x) = v
  symm _ _ he := by
    obtain ⟨x,hx,hu,hv⟩ := he
    exact ⟨F c x,((h.pair c).color x).trans hx,hv,by rw [(h.pair c).inverse x,hu]⟩
  loopless _ he := by
    obtain ⟨x,_,hu,hv⟩ := he
    exact (h.edges c x).ne (hu.trans hv.symm)

omit [Fintype V] [Fintype I]

omit [Fintype Y] in
lemma source (i : I) (c : Fin k) : second h i c ≤ D i := by
  rintro _ _ ⟨x,rfl,rfl,rfl⟩
  exact h.edges c x

omit [Fintype Y] in
lemma apart (i : I) : Apart (second h i) univ := by
  rintro c _ d _ u v ⟨x,_,hx,hu⟩ ⟨y,_,hy,hv⟩
  exact congrArg Sigma.fst (h.unique c x d y (hx.trans hy.symm) (hu.trans hv.symm))

lemma degree (i : I) (c : Fin k) (v : Y) :
    (second h i c).degree v = (leftOver B (R i c v)).card := by
  let g (x : ↥(leftOver B (R i c v))) := siteOf B R c (F c ⟨i,v,x⟩)
  have he : (second h i c).neighborFinset v = univ.image g := by
    ext u
    rw [mem_neighborFinset]
    constructor
    · rintro ⟨⟨j,w,x⟩,hj,hw,hx⟩
      change j = i at hj
      change w = v at hw
      subst j w
      exact mem_image.mpr ⟨x,mem_univ _,hx⟩
    · intro hu
      obtain ⟨x,_,rfl⟩ := mem_image.mp hu
      exact ⟨⟨i,v,x⟩,rfl,rfl,rfl⟩
  have hi : Function.Injective g := by
    intro x y he
    have hh := h.unique c ⟨i,v,x⟩ c ⟨i,v,y⟩ rfl he
    exact Subtype.ext (congrArg (fun z : Σ c, Port B R c => tokenOf B R z.1 z.2) hh)
  rw [← card_neighborFinset_eq_degree,he,card_image_of_injective _ hi,card_univ,
    Fintype.card_coe]

end Ports

end LinearArboricity.Payment
