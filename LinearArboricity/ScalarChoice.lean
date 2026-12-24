import LinearArboricity.ScalarTopics

/-! Scheduling all scalar tests on one level. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Body Scale Payment

universe u

variable {W V J I : Type u} [Fintype W] [Fintype V] [Fintype J] [Fintype I]
    {E : Type*} {T : J → I → V → Finset E} {name : E → W} {cap : J → ℝ}
    {d K : ℕ} {D : J → Task V K} {q t k N : ℝ}

def ScalarOK (D : J → Task V K) (d : ℕ) (q t k : ℝ) (X : Finset V)
    (T : J → I → V → Finset E) (name : E → W) (bit : E → Bool) (x : W → Bool) :=
  ∀ j i Y s, (D j).Region q t Y s → ∀ g, (D j).Coefficient d g →
    ∀ a, |∑ v, TagTest.restrict (zone X Y a) g v *
      TagTest.inc (co T name bit j i) k x v| ≤ L2 d ^ 12 / L4 d * s

theorem Law.all_scalars (h : Law T name k K cap N) (bit : E → Bool)
    (hd : Pool.Large d) (z : Regime k K d (L4 d) N cap)
    (hi : Fintype.card I ≤ d) (he : ∀ j, Sites (D j) d q t) (X : Finset V) :
    Checked d (ScalarOK D d q t k X T name bit) := by
  let L := Σ j : J, Topics (D j) I
  let Y (l : L) := zone X (place (D l.1) l.2.2.1) l.2.2.2.2
  let g (l : L) := TagTest.restrict (Y l) (vector (D l.1) d l.2.2.2.1)
  let s (l : L) := placeScale (D l.1) q t l.2.2.1
  have hh (l : L) : TagTest.Vector (Y l) (g l) (s l) (L2 d^12) :=
    (he l.1).line hd X _ _ _
  have hx (l : L) : L4 d ^ 5 ≤ s l :=
    ((he l.1).sets _ _ (places (D l.1) q t l.2.2.1)).2.2
  have hs := h.scalars bit z (rows_of_sigma (F := fun j => Topics (D j) I)
    (fun j => (he j).frequency hd hi)) hh hx (pow_pos hd.regular.pos _)
    (fun l => l.2.1)
  obtain ⟨A,f,Y',X',y,c,c',e,t',o,p,r⟩ := hs
  refine ⟨A,f,Y',X',y,c,c',e,t',o,p,?_⟩
  intro x h' j i Y s hy g hg a
  obtain ⟨p,rfl,rfl⟩ := place_in hy
  obtain ⟨b,rfl⟩ := vector_in hg
  exact le_of_not_gt (r x h' ⟨j,i,p,b,a⟩)

end LinearArboricity.Fragments
