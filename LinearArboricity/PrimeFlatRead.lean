import LinearArboricity.PrimeFlatFee

/-! A coordinate assigned to a tag reads the same sign when the
tag is viewed as an arc. Values at real arcs never enter a tag test. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {k d c r n : ℕ}
    {D : J → Task V k} {q t : ℝ} {M : J → V → ℕ}

variable {R : Type u} [Fintype R] {name : U → R} {X : Finset V}

omit [Fintype J] [Fintype I] [Fintype V] [Fintype R] in
lemma flat_uses (l : Labels U J I V) (x : R) (name : U → R) (j : J) (i : I) (v : V) (y : R) :
    uses (pile l) (Sum.elim (fun _ => x) name) j i v y = uses l.tags name j i v y := by
  rw [uses,Fragments.mult,Fragments.fiber,pile,filter_image,
    card_image_of_injective _ Sum.inr_injective]
  rfl

theorem flat_choose [Nonempty R]
    (hs : Subjects D d q t) (h : Book D M d q t (number l) c r)
    (s : Source D M d) (hr : (r:ℝ) ≤ L2 d ^ 2)
    (hn : (n : ℝ) ≤ L2 d^25) (hp : Turn.Capacity l H c)
    (hl : Law l.tags name c k (fun _ => 12) (8*(d:ℝ)^3)) (ha : Limited l.tags name 12)
    (bit : U → Bool) (X : Finset V) :
    ∃ x, Turn.Checks l (readBit name bit x) D X q t c d n := by
  obtain ⟨y⟩ : Nonempty R := inferInstance
  let nm := Sum.elim (fun _ : I × Sym2 V => y) name
  let bt := Sum.elim (fun _ : I × Sym2 V => false) bit
  have hz : Law (pile l) nm c k (fun _ => 12) (8*↑(d^3)) := by
    refine ⟨hl.pos,hl.cost,hl.positive,hl.bound,hp.all,?_,?_⟩
    · intro j w
      simp only [nm,flat_uses]
      exact hl.each _ _
    · intro w
      simp only [nm,flat_uses,Nat.cast_pow]
      exact hl.total _
  have hx : Limited (pile l) nm 12 := by
    intro i v w
    simp only [nm,flat_uses]
    exact ha _ _ _
  obtain ⟨x,ht,hf⟩ := hz.flat_choose hx hs bt X (hp.room h) (flat_mass l hs h s hr) hn
  refine ⟨x,R,inferInstance,nm,bt,x,hz,ht,hf,fun _ _ _ => rfl,?_⟩
  intro j i v u
  rw [number,branch_pile,Fragments.child,pile,filter_image,
    card_image_of_injective _ Sum.inr_injective]
  congr 1
  ext z
  simp [readBit,nm,bt,and_assoc]

end LinearArboricity.Channel
