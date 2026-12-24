import LinearArboricity.PrimeHalveParity
import LinearArboricity.PrimeHalveFees
import LinearArboricity.PrimeHalveSlots

/-! Simultaneous halving of activated parts at every cost divisible
by four. The same random signs determine real edges, tag tests and
side charges. No edge is transferred in this step. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Fragments

universe u

variable {V I J W : Type u} [Fintype V] [Fintype I] [Fintype W] [Fintype J]
    {L : W → SimpleGraph V} {T : Finset (W × V)} {p : W × V → W × V → Bool}
    {tags : J → W → V → Finset I} {large : J → Prop} {place : I → (W × V) × Bool}
    {f : I → Bool} {k d c : ℕ}

theorem halve (h : Within (prepare tags large place f) (sheets L) T p c)
    (hc : 4 ∣ c) (hd : 1 ≤ d) (hu : Distinct tags)
    (hp : ∀ j i v a, a ∈ tags j i v → (place a).1 = (i,v))
    (hs : ∀ i v, ∑ j, ((tags j i v).card : ℝ) ≤ 2*c)
    (hk : Fintype.card W * c = k) (hk' : 0 < k) :
    ∃ (R : Type u) (_ : Fintype R) (name : I → R) (bit : I → Bool),
      Law tags name c k (fun _ => 12) (8*(d:ℝ)^3) ∧ ∀ x : R → Bool,
      let z := readBit name bit x
      (∀ j, ∑ i, charge (prepare tags large place f).node f z (j,i) ≤
        2 * (⌈(((Fragments.tagsAt tags j).card:ℝ) + Fintype.card W)/(d:ℝ)^3⌉₊ : ℤ)) ∧
      ∃ F : W → Bool → SimpleGraph V,
        (∀ i v u, (L i).Adj v u ↔ ∃! b, (F i b).Adj v u) ∧ (∀ i b, F i b ≤ L i) ∧
        ∀ b a, (usedAt (sheets (fun i => F i b)) T p a).card +
          (((prepare tags large place f).used T a).filter (fun e => z e = b)).card ≤
            quota T (c/2) a := by
  obtain ⟨name,bit,δ⟩ := Level.signed h hc (Level.assigned hu hp large f)
    (Level.balanced hu large place f) hd
  let e := Level.label (prepare tags large place f) L T p c
  refine ⟨_,inferInstance,name ∘ e,bit ∘ e,Level.law δ rfl hu hp hs hk hk',?_⟩
  intro x
  exact ⟨Level.charges δ rfl hu x,Level.child (readBit name bit x),Level.partition _,
    Level.child_le _,Level.capacity δ h hc x⟩

end LinearArboricity.Terminal.Project
