import LinearArboricity.ScalarChoice

/-! The two sides and the three neighborhood tests at one level.
The extra test uses the original expander, with scale d − 1. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Body Scale Payment

universe u

variable {W V J I : Type u} [Fintype W] [Fintype V] [Fintype J] [Fintype I]
    {E : Type*} {T : J → I → V → Finset E} {name : E → W} {cap : J → ℝ}
    {d K : ℕ} {D : J → Task V K} {q t k N : ℝ}

def Neighborhoods (D : J → Task V K) (d : ℕ) (k : ℝ) (X : Finset V)
    (T : J → I → V → Finset E) (name : E → W) (bit : E → Bool) (x : W → Bool) :=
  ∀ j i v, v ∈ verts (D j).J → (D j).J.degree v < d → ∀ g, (D j).Coefficient d g →
    ∀ a, |∑ y, TagTest.restrict (zone X ((D j).J.neighborFinset v) a) g y *
      TagTest.inc (co T name bit j i) k x y| ≤ L2 d ^ 12 / L4 d * (d-1:ℝ)

noncomputable def originalPlace (D : Task V K) (d : ℕ) (p : Place D) : Finset V :=
  match p.2 with
  | none => ∅
  | some v => if D.J.degree v.val < d then D.J.neighborFinset v.val else ∅

theorem original_size (D : Task V K) (d : ℕ) (p : Place D) (hd : 1 ≤ (d:ℝ)) :
    originalPlace D d p ⊆ verts D.J ∧ ((originalPlace D d p).card:ℝ) ≤ 2*(d-1:ℝ) := by
  rcases p with ⟨b,_|v⟩
  · simp only [originalPlace,empty_subset,card_empty,Nat.cast_zero,true_and]
    linarith
  simp only [originalPlace]
  split
  next h =>
    refine ⟨fun y hy => mem_verts.mpr ⟨v.val,((mem_neighborFinset _ _ _).mp hy).symm⟩,?_⟩
    rw [card_neighborFinset_eq_degree]
    have hl : (D.J.degree v.val:ℝ) + 1 ≤ d := by exact_mod_cast h
    linarith
  next =>
    simp only [empty_subset,card_empty,Nat.cast_zero,true_and]
    linarith

theorem Sites.original_line {D : Task V K} (h : Sites D d q t) (hd : Pool.Large d)
    (X : Finset V) (p : Place D) (a b : Bool) :
    TagTest.Vector (zone X (originalPlace D d p) b)
      (TagTest.restrict (zone X (originalPlace D d p) b) (vector D d a)) (d-1:ℝ) (L2 d^12) := by
  obtain ⟨hu,hs⟩ := original_size D d p (by linarith only [hd.regular.degree])
  have he : zone X (originalPlace D d p) b ⊆ originalPlace D d p := by
    unfold zone
    split
    · exact inter_subset_left
    · exact Subset.refl _
  have hh := vector_expander hd.regular h.expander (he.trans hu)
    ((Nat.cast_le.mpr (card_le_card he)).trans hs)
  cases a
  · exact hh.2
  · exact hh.1

theorem Sites.both_frequency {D : Task V K} (h : Sites D d q t) (hd : Pool.Large d) (hi : Fintype.card I ≤ d) :
    (Fintype.card (Topics D I × Bool) : ℝ) ≤ width (L4 d) := by
  have hh : (7:ℝ) ≤ L2 d ^ 2000 :=
    (show (7:ℝ) ≤ 16 by norm_num).trans (hd.regular.scale.trans
      (le_self_pow₀ hd.regular.one (by decide)))
  have he : 2 ≤ n0 d := by
    refine le_trans ?_ hd.dom
    exact_mod_cast hd.four.trans (scale_range hd).high
  apply le_trans _ (scale_width hd (n := 7) (by exact_mod_cast hh))
  simp only [Topics,Place,Fintype.card_prod,Fintype.card_bool,Fintype.card_option,
    Fintype.card_coe]
  have hx : (verts D.J).card + 1 ≤ n0 d * n0 d :=
    (show (verts D.J).card + 1 ≤ n0 d * 2 by have := h.size; omega).trans
      (Nat.mul_le_mul_left _ he)
  rw [← Nat.cast_pow]
  apply Nat.cast_le.mpr
  have ha := Nat.mul_le_mul (hi.trans hd.dom) (Nat.mul_le_mul (Nat.mul_le_mul he hx)
    (Nat.mul_le_mul he he))
  exact (Nat.mul_le_mul ha he).trans_eq (by ring)

theorem Law.physical_scalars (h : Law T name k K cap N) (bit : E → Bool)
    (hd : Pool.Large d) (z : Regime k K d (L4 d) N cap)
    (hi : Fintype.card I ≤ d) (he : ∀ j, Sites (D j) d q t) (X : Finset V)
    (hmin : Stage.minimum d ≤ K) (hmax : K ≤ d) :
    Checked d (fun x => ScalarOK D d q t k X T name bit x ∧ Neighborhoods D d k X T name bit x) := by
  have hx' : L4 d ^ 5 ≤ (d:ℝ) - 1 := by
    have hu := (Stage.minimum_bound d).trans (Nat.cast_le.mpr (hmin.trans hmax))
    have ht : 2 ≤ L4 d ^ 5 := (by norm_num : (2:ℝ) ≤ 100).trans
      ((scale_range hd).large.trans (le_self_pow₀ hd.one (by decide)))
    rw [show 10 = 5+5 by rfl, pow_add] at hu
    nlinarith only [ht,hu]
  let L := Σ j : J, Topics (D j) I × Bool
  let Y (l : L) := zone X
    (if l.2.2 then originalPlace (D l.1) d l.2.1.2.1 else place (D l.1) l.2.1.2.1) l.2.1.2.2.2
  let g (l : L) := TagTest.restrict (Y l) (vector (D l.1) d l.2.1.2.2.1)
  let s (l : L) := if l.2.2 then (d-1:ℝ) else placeScale (D l.1) q t l.2.1.2.1
  have hh (l : L) : TagTest.Vector (Y l) (g l) (s l) (L2 d^12) := by
    rcases l with ⟨j,⟨i,p,b,a⟩,_|_⟩
    · exact (he j).line hd X p b a
    · exact (he j).original_line hd X p b a
  have hx (l : L) : L4 d ^ 5 ≤ s l := by
    unfold s
    split
    · exact hx'
    · exact ((he l.1).sets _ _ (places (D l.1) q t l.2.1.2.1)).2.2
  have hs := h.scalars bit z (rows_of_sigma (F := fun j => Topics (D j) I × Bool)
    (fun j => (he j).both_frequency hd hi)) hh hx (pow_pos hd.regular.pos _)
    (fun l => l.2.1.1)
  obtain ⟨A,f,Y',X',y,c,c',e,t',o,p,r⟩ := hs
  refine ⟨A,f,Y',X',y,c,c',e,t',o,p,?_⟩
  intro x h'
  constructor
  · intro j i Z u hy f hg a
    obtain ⟨p,rfl,rfl⟩ := place_in hy
    obtain ⟨b,rfl⟩ := vector_in hg
    exact le_of_not_gt (r x h' ⟨j,⟨i,p,b,a⟩,false⟩)
  · intro j i v hv hdv f hg a
    obtain ⟨b,rfl⟩ := vector_in hg
    have hu := le_of_not_gt (r x h' ⟨j,⟨i,(true,some ⟨v,hv⟩),b,a⟩,true⟩)
    simpa [g,Y,s,originalPlace,hdv] using hu

end LinearArboricity.Fragments
