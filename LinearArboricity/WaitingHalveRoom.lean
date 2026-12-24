import LinearArboricity.WaitingHalveSparse

/-! Mapping the two slot counts into the corresponding child
gives the new capacities. No vacancy data are needed. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Fragments Links Scale Body Scores Directions

universe u

variable {V J W R I : Type u} [Fintype R] [Fintype W] [Fintype J] [Fintype V]
    [Fintype I] {G : SimpleGraph V} {k d K c : ℕ} {task : J → Task V k}
    {limit q t low η : ℝ} {L : W → SimpleGraph V} {tags : J → W → V → Finset I}
    {loc : I → W × V} {i : W} {B : Finset J} {v : V} {z : I → Bool} {part : I → Bool}
    {T : Finset (W × V)} {p : W × V → W × V → Bool}
    {sample : W → Qualified G task d limit → Finset V}
    {name : I → R} {bit : I → Bool}

variable {C : W → Bool → SimpleGraph V} {U U' : Type*}
    {D : Input (W × V) I U} {E : Input ((W × Bool) × V) I U'}

lemma used_iff {X Y : Type*} (D : Input X I Y) (A : Finset X) (v : X) (b : Bool) (e : I) :
    e ∈ D.used A (v,b) ↔ (D.place e).1 = v ∧ (if v ∈ A then (D.place e).2 else false) = b := by
  simp [Input.used,site]
  intro he
  rw [he]

lemma usedAt_iff {X : Type*} [Fintype X] {H : SimpleGraph X} {A : Finset X}
    {f : X → X → Bool} {v u : X} {a : Bool} :
    u ∈ usedAt H A f (v,a) ↔ H.Adj v u ∧ (if v ∈ A then f v u else false) = a := by
  simp [usedAt,slot]

lemma used_child {b a : Bool}
    (hd : ∀ e, D.place e = assigned loc part e)
    (he : ∀ e, E.place e = assigned (branchLoc loc z) part e) :
    E.used (duplicate T) (((i,b),v),a) ⊆ (D.used T ((i,v),a)).filter (fun e => z e = b) := by
  intro e h
  obtain ⟨h,h'⟩ := (used_iff _ _ _ _ _).mp h
  simp only [he,assigned,branchLoc,Prod.mk.injEq] at h
  have hh : loc e = (i,v) := Prod.ext h.1.1 h.2
  refine mem_filter.mpr ⟨(used_iff _ _ _ _ _).mpr ⟨by simp [hd,assigned,hh],?_⟩,h.1.2⟩
  simpa [he,hd,assigned,duplicate,forget] using h'

lemma usedAt_child (C : W → Bool → SimpleGraph V) (b a : Bool) (T : Finset (W × V))
    (p : W × V → W × V → Bool) (i : W) (v : V) :
    (usedAt (sheets (nextGraph C)) (duplicate T) (copyParts p) (((i,b),v),a)).card ≤
      (usedAt (sheets (fun i => C i b)) T p ((i,v),a)).card := by
  refine card_le_card_of_injOn forget ?_ ?_
  · rintro ⟨⟨j,t⟩,u⟩ hx
    obtain ⟨hh,hp⟩ := usedAt_iff.mp hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh.1
    refine usedAt_iff.mpr ⟨⟨rfl,hh.2⟩,?_⟩
    simpa [duplicate,forget,copyParts] using hp
  · intro x hx y hy he
    have hx' := (usedAt_iff.mp hx).1.1
    have hy' := (usedAt_iff.mp hy).1.1
    exact Prod.ext (hx'.symm.trans hy') (congrArg (fun x : W × V => x.2) he)

def Capacity (D : Input (W × V) I U) (C : W → Bool → SimpleGraph V)
    (T : Finset (W × V)) (p : W × V → W × V → Bool) (c : ℕ) (z : I → Bool) :=
  ∀ b a, (usedAt (sheets (fun i => C i b)) T p a).card +
    ((D.used T a).filter (fun e => z e = b)).card ≤ quota T (c/2) a

lemma Capacity.next (h : Capacity D C T p c z)
    (hd : ∀ e, D.place e = assigned loc part e)
    (he : ∀ e, E.place e = assigned (branchLoc loc z) part e) :
    Within E (sheets (nextGraph C)) (duplicate T) (copyParts p) (c/2) := by
  rintro ⟨⟨⟨i,b⟩,v⟩,a⟩
  refine (Nat.add_le_add (usedAt_child C b a T p i v) (card_le_card (used_child hd he))).trans
    ((h b ((i,v),a)).trans ?_)
  simp [quota,duplicate,forget]

end LinearArboricity.Terminal.Project
