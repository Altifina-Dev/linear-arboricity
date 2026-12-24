import LinearArboricity.PrimeHalveTags

/-! A single bound on the charges at all hubs of an expander.
The bound uses its number of tags over the whole level. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.Project.Level
open Signs Splitting Links Fragments

universe u

variable {V I J W : Type u} [Fintype V] [Fintype I] [Fintype W] [Fintype J]
    {D : Input (W × V) I (J × W)} {L : W → SimpleGraph V} {T : Finset (W × V)} {p : W × V → W × V → Bool}
    {c k d : ℕ}

variable {tags : J → W → V → Finset I} {large : J → Prop}
    {place : I → (W × V) × Bool} {f : I → Bool}

variable {R : Type u} {name : Inputs D L T p c → R} {bit : Inputs D L T p c → Bool}
    (δ : Decision (ends D L T p c) (polarity D L T p c) univ hub free (d^3) name bit)

def mark (V : Type u) (j : J) (i : W) : Node V J W := .inr (.inl (j,i))

omit [Fintype W] [Fintype J] [Fintype V] in
lemma mark_inj (j : J) : Function.Injective (mark (W := W) V j) :=
  fun _ _ h => (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2

omit [Fintype J] [Fintype V] in
lemma hubs (j : J) (v : Node V J W) :
    hub v = some (some j) ↔ v ∈ univ.image (mark V j) := by
  rcases v with v|⟨a,i⟩|w <;> simp [hub,mark,eq_comm]

lemma recognizes (he : D = prepare tags large place f) (hu : Distinct tags)
    (j : J) (e : Inputs D L T p c) (a : Bool)
    (h : hub (ends D L T p c e a) = some (some j)) :
    e ∈ (Fragments.tagsAt tags j).map (label D L T p c) := by
  rcases e with e|i|u
  · contradiction
  · cases a
    · contradiction
    · change hub (Sum.inr (outlet D i) : Node V J W) = _ at h
      cases h' : D.node i with
      | none => simp [outlet,h',hub] at h
      | some z =>
        simp only [outlet,h',hub,Sum.elim_inr,Sum.elim_inl,Option.some.injEq] at h
        rw [he] at h'
        have hh := chosen_mem ((chosen_at_iff (large := large) (f := f) hu).mp h')
        obtain ⟨v,hv⟩ := bundle_mem.mp hh.2
        refine mem_map.mpr ⟨i,Fragments.mem_tagsAt.mpr ⟨z.2,v,?_⟩,rfl⟩
        rwa [← h]
  · cases a <;> simp [hub,ends] at h

include δ in
theorem charges (he : D = prepare tags large place f) (hu : Distinct tags)
    (x : R → Bool) (j : J) :
    ∑ i, charge D.node D.side (readBit name bit x ∘ label D L T p c) (j,i) ≤
      2 * (⌈(((Fragments.tagsAt tags j).card:ℝ) + Fintype.card W)/(d:ℝ)^3⌉₊ : ℤ) := by
  let U := univ.image (mark (W := W) V j)
  have hh : U.filter free = ∅ := by
    refine filter_eq_empty_iff.mpr fun v hv hf => ?_
    have ht := (hubs _ _).mpr hv
    unfold free at hf
    simp only [ht,Option.some.injEq,reduceCtorEq] at hf
  have ha := δ.fees x (some j) ((Fragments.tagsAt tags j).map (label D L T p c))
    (fun e _ a => recognizes he hu j e a) U (hubs j)
  rw [hh,card_empty,Nat.cast_zero,add_zero,card_map] at ha
  unfold U at ha
  rw [sum_image (mark_inj j).injOn,card_image_of_injective _ (mark_inj j),card_univ,
    Nat.cast_pow] at ha
  simp only [mark,at_hub] at ha
  exact ha

end LinearArboricity.Terminal.Project.Level
