import LinearArboricity.TurnFirm

/-! Permit a defect at the free vertex of the group, at a transferred
midpoint, or at an assigned hub. The number of group indices charged
to any one hub is bounded by the allocation theorem. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

variable {S : Finset (Dart I V U J k)} {i : I} {x y : V} {j : J}
    {X : Finset V} {e : Sym2 V}

variable {d : ℕ} {w : J → ℝ} {M : Finset (Sym2 V)}

def Route (l : Labels U J I V) (H : I → SimpleGraph V) (R : I → V → Finset V)
    (k : ℕ) (M : Finset (Sym2 V)) (d : ℕ) (w : J → ℝ) (P : Point I V J → Prop) : Prop :=
  (∀ T ∈ components (ends l R k) (wires l H k), ∃ x, Incident (ends l R k) T x ∧ P x) ∧
  (∀ v, P v → flagHub v = none → ∃ i e, v = center i e ∧ e ∈ M) ∧
  ∀ j, ((univ.filter (fun i => P (port i j))).card:ℝ) ≤
    100 * Fintype.card I * w j / d + 1

set_option maxHeartbeats 900000 in
theorem routes (s : Suitable l H R o k)
    (hd : 0 < (d:ℝ)) (hw : ∀ j, 0 ≤ w j)
    (hr : ∀ z : Cell l H R k,
      (∃ e ∈ M, Incident (ends l R k) z.val.2 (center z.val.1 e)) ∨
      (d:ℝ)/100 ≤ ∑ j ∈ ports z, w j) :
    ∃ P, Route l H R k M d w P := by
  let A := {z : Cell l H R k // (d:ℝ)/100 ≤ ∑ j ∈ ports z, w j}
  let g (z : A) := z.val.val.1
  have ha : ∀ z : A, (d:ℝ)/100 ≤ ∑ j ∈ ports z.val, w j := fun z => z.property
  have hb : ∀ z t : A, g z = g t → ∀ j ∈ ports z.val, j ∈ ports t.val → z = t := by
    intro z t he j hx hy
    exact Subtype.ext (shared_port (z := z.val) (w := t.val) he hx hy)
  obtain ⟨f,hf,hu⟩ := allocate (I := A) (B := I) (J := J) (g := g)
    (A := fun z : A => ports z.val) (w := w) (d := (d:ℝ)) hd hw ha hb
  let P (v : Point I V J) :=
    (∃ i, v = idle i) ∨ (∃ i e, v = center i e ∧ e ∈ M) ∨
      ∃ z, v = port (g z) (f z)
  refine ⟨P,?_,?_,?_⟩
  · intro T hT
    have hc := mem_components.mp hT
    by_cases h : ∃ i, Incident (ends l R k) T (idle i)
    · obtain ⟨i,hi⟩ := h
      exact ⟨_,hi,Or.inl ⟨i,rfl⟩⟩
    push Not at h
    obtain ⟨i,hi⟩ := has_vertex hc h s
    let z : Cell l H R k := ⟨(i,T),hc,h i,hi⟩
    rcases hr z with ⟨e,he,hv⟩|hh
    · exact ⟨_,hv,Or.inr (Or.inl ⟨i,e,rfl,he⟩)⟩
    let a : A := ⟨z,hh⟩
    exact ⟨port (g a) (f a),(mem_filter.mp (hf a)).2,Or.inr (Or.inr ⟨a,rfl⟩)⟩
  · rintro _ (⟨i,rfl⟩|he|⟨z,rfl⟩) hx
    · contradiction
    · exact he
    · contradiction
  · intro j
    have he : univ.filter (fun i => P (port i j)) ⊆
        (univ.filter (fun a => f a = j)).image g := by
      intro i hi
      have hh := (mem_filter.mp hi).2
      simp only [P,port,idle,center,Prod.mk.injEq,Option.some.injEq,Option.some_ne_none,
        Sum.inr.injEq,Sum.inr_ne_inl,false_and,and_false,exists_false,false_or] at hh
      obtain ⟨a,ha,hj⟩ := hh
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hj.symm⟩,ha.symm⟩
    convert (Nat.cast_le.mpr ((card_le_card he).trans card_image_le)).trans (hu j) using 3
    congr 1

end LinearArboricity.Channel.Turn
