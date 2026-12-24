import LinearArboricity.ChannelTrace
import LinearArboricity.ChannelRoom

/-! The common tag hypotheses at a level of a directed split. -/

open Finset
open scoped Classical

namespace LinearArboricity.Channel
open Fragments Body Scale Payment

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {d K r n : ℕ} {D : J → Task V K} {q t : ℝ} {X Y : Finset V}
    {M : J → V → ℕ} {w : U → Bool} {a b : ℝ}

open Splitting

variable {T : I → Finset (Sym2 V)} {o : I → V → V → Bool} {k : ℕ}

noncomputable def toll (d : ℕ) (a : ℝ) (r : ℕ) := a + 10*r/Real.log d^3

structure Data (D : J → Task V K) (M : J → V → ℕ) (d n : ℕ)
    (q t : ℝ) (l : Labels U J I V) (k r : ℕ) (X : Finset V) (a : ℝ)
    (T : I → Finset (Sym2 V)) (o : I → V → V → Bool) : Prop where
  fits : Fits l T o k
  account : Accounts D l d r
  tests : Record D M d n q t l k r X (toll d a r)

theorem Data.ready (p : Data D M d n q t l k r X a T o)
    (s : Source D M d) (h : Subjects D d q t) (hr : (r:ℝ) ≤ L2 d ^ 2) :
    Room (pile l) D k ∧
    (∀ i j, ∑ v, ((pile l j i v).card : ℝ) ≤ 4*k*weight d (D j).J) ∧
    Protect.Measures (fun p : J × I => density (number l) k p.1 p.2)
      (fun p => 2 * weight d (D p.1).J) 1 d :=
  ⟨p.fits.room p.tests.book,fun i j => p.tests.book.mass h hr j i (s.union j)
    (s.apart j) (s.balanced j) (s.size j),p.tests.book.protect h hr s⟩

theorem Data.child (p : Data D M d n q t l (2*k) r X a T o)
    (s : Source D M d) (h : Subjects D d q t)
    (hw : CheckedTags D l X q t (2*k) d n w) {Z : I × Bool → Finset (Sym2 V)}
    (he : Fits (l.branch w) Z (o ∘ Prod.fst) k)
    (hx : X ⊆ Y)
    (ha : ∀ j i, ∑ v ∈ Y \ X, density (number l) (2*k) j i v ≤
      2/Real.log d^3 * (2*weight d (D j).J)) :
    Data D M d n q t (l.branch w) k (r+1) Y a Z (o ∘ Prod.fst) := by
  have ht := p.tests
  rw [Nat.cast_mul,Nat.cast_ofNat] at ht
  have hy : Enough (number (l.branch w)) (2*k/2) := by
    rw [show 2*(k:ℝ)/2 = k by ring]
    exact he.enough
  have hh := ht.step s h hw hy hx ha
  have h' : toll d a r + 2/Real.log d^3 + 4*(2/Real.log d^3) = toll d a (r+1) := by
    unfold toll
    rw [Nat.cast_succ]
    ring
  rw [h',show 2*(k:ℝ)/2 = k by ring] at hh
  exact ⟨he,p.account.step hw,hh⟩

end LinearArboricity.Channel
