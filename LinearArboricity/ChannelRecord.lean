import LinearArboricity.CountFamily
import LinearArboricity.CountWaste
import LinearArboricity.ChannelLevel

/-! Advancing the four tests, the family tests and the blocked mass
by one split. -/

open Finset
open scoped Classical

namespace LinearArboricity.Channel
open Fragments Body Scale Payment

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {d K r n : ℕ} {D : J → Task V K} {q t k : ℝ} {X Y : Finset V}
    {M : J → V → ℕ} {w : U → Bool} {a b : ℝ}

noncomputable def number (l : Labels U J I V) (j : J) (i : I) (v : V) :=
  (pile l j i v).card

structure Record (D : J → Task V K) (M : J → V → ℕ) (d n : ℕ)
    (q t : ℝ) (l : Labels U J I V) (k : ℝ) (r : ℕ) (X : Finset V) (a : ℝ) : Prop where
  book : Book D M d q t (number l) k r
  families : FamilyBook D M d n (number l) k
  blocked : Waste D (number l) k d X a

theorem Record.step (p : Record D M d n q t l k r X a)
    (s : Source D M d) (h : Subjects D d q t)
    (hw : CheckedTags D l X q t k d n w) (he : Enough (number (l.branch w)) (k/2))
    (hx : X ⊆ Y)
    (ha : ∀ j i, ∑ v ∈ Y \ X, density (number l) k j i v ≤ b * (2*weight d (D j).J)) :
    Record D M d n q t (l.branch w) (k/2) (r+1) Y (a+2/Real.log d^3+4*b) := by
  obtain ⟨W,inst,name,bit,x,hl,ht,hf,hc⟩ := hw.good
  have hc' : Counts (pile l) name bit x (number l) (number (l.branch w)) :=
    ⟨fun _ _ _ => rfl,hc⟩
  have hb (j : J) : (fun _ : J => (12:ℝ)) j ≤ 2*L2 d^600 := by
    have hh := h.large.regular.scale.trans
      (le_self_pow₀ h.large.regular.one (by decide : 600 ≠ 0))
    dsimp
    linarith
  exact ⟨p.book.step h s.panels he hc' hl hb ht,p.families.step hc' hf,
    p.blocked.next p.book s h hc' ht hx ha⟩

end LinearArboricity.Channel
