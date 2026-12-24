import LinearArboricity.PrimeHalve

/-! The halving signs also satisfy the per-vertex influence
required for the tests of whole families of expanders. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Fragments

universe u

variable {V I J W : Type u} [Fintype V] [Fintype I] [Fintype W] [Fintype J]
    {L : W → SimpleGraph V} {T : Finset (W × V)} {p : W × V → W × V → Bool}
    {tags : J → W → V → Finset I} {large : J → Prop} {place : I → (W × V) × Bool}
    {f : I → Bool} {k d c : ℕ}

namespace Level

open Signs

variable {D : Input (W × V) I (J × W)}
variable {R : Type u} {name : Inputs D L T p c → R} {bit : Inputs D L T p c → Bool}
    (δ : Decision (ends D L T p c) (polarity D L T p c) univ hub free (d^3) name bit)

include δ in
lemma limited (hu : Distinct tags)
    (hp : ∀ j i v a, a ∈ tags j i v → (D.place a).1 = (i,v)) :
    Limited tags (name ∘ label D L T p c) 12 := by
  let g := fun i b => ends D L T p c (label D L T p c i) b
  have ha : Influence g univ hub (d^3) (name ∘ label D L T p c) :=
    δ.toInfluence.pull (label D L T p c) id (fun _ _ => mem_univ _) (by intros; rfl)
      (by intros; rfl)
  intro i v w
  rw [hu.vertex]
  let A := univ.biUnion (fun j => tags j i v)
  let Y : Finset (Node V J W) := {.inl ((i,v),true),.inl ((i,v),false)}
  have hy : Y.card ≤ 3 := (card_insert_le _ _).trans (by simp)
  have he (a) (h : a ∈ A) : ∃ b, g a b ∈ Y := by
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    refine ⟨false,?_⟩
    change (Sum.inl (site T (D.place a)) : Node V J W) ∈ Y
    simp only [site,hp _ _ _ _ hj]
    cases h : (D.place a).2 <;> by_cases ht : (i,v) ∈ T <;> simp [Y,ht]
  have hi := (ha.few w A (subset_univ A) Y he).trans (Nat.mul_le_mul_left 4 hy)
  exact_mod_cast (show (A.filter fun f => (name ∘ label D L T p c) f = w).card ≤ 12 from hi)

end Level

theorem halve_limited (h : Within (prepare tags large place f) (sheets L) T p c)
    (hc : 4 ∣ c) (hd : 1 ≤ d) (hu : Distinct tags)
    (hp : ∀ j i v a, a ∈ tags j i v → (place a).1 = (i,v))
    (hs : ∀ i v, ∑ j, ((tags j i v).card : ℝ) ≤ 2*c)
    (hk : Fintype.card W * c = k) (hk' : 0 < k) :
    ∃ (R : Type u) (_ : Fintype R) (_ : Nonempty R) (name : I → R) (bit : I → Bool),
      Law tags name c k (fun _ => 12) (8*(d:ℝ)^3) ∧
      Limited tags name 12 ∧ ∀ x : R → Bool,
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
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card W by
    by_contra! hW
    rw [le_zero_iff.mp hW,zero_mul] at hk
    omega)
  refine ⟨_,inferInstance,?_,name ∘ e,bit ∘ e,Level.law δ rfl hu hp hs hk hk',?_,?_⟩
  · exact ⟨((.inr (.inr (.inr i)),false),false)⟩
  · exact Level.limited δ hu hp
  intro x
  exact ⟨Level.charges δ rfl hu x,Level.child (readBit name bit x),Level.partition _,
    Level.child_le _,Level.capacity δ h hc x⟩

end LinearArboricity.Terminal.Project
