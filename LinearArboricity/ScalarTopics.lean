import LinearArboricity.TagPairs
import LinearArboricity.PaymentSplit

/-! The list of scalar tests for a physical expander. It includes
both coefficients, both sides, the two types of neighborhoods
and the restrictions to the current set of blocked vertices. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Body Scale Payment

universe u

variable {V : Type u} [Fintype V] {k d : ℕ} {D : Task V k} {q t : ℝ}

abbrev Place (D : Task V k) := Bool × Option ↥(verts D.J)

noncomputable def place (D : Task V k) (p : Place D) : Finset V :=
  match p.2 with
  | none => if p.1 then D.A else D.B
  | some v => if p.1 then D.Q.neighborFinset v.val else D.R.neighborFinset v.val

noncomputable def placeScale (D : Task V k) (q t : ℝ) (p : Place D) : ℝ :=
  match p.2 with
  | none => (verts D.J).card
  | some _ => if p.1 then t else 2*q

noncomputable def vector (D : Task V k) (d : ℕ) (a : Bool) (x : V) :=
  if a then (1:ℝ) else 1 / share d D.J x

theorem places (D : Task V k) (q t : ℝ) (p : Place D) :
    D.Region q t (place D p) (placeScale D q t p) := by
  rcases p with ⟨a,_|v⟩
  · left
    cases a <;> simp [place,placeScale]
  · right
    refine ⟨v.val,v.property,?_⟩
    cases a <;> simp [place,placeScale]

theorem place_in {Y : Finset V} {s : ℝ} (h : D.Region q t Y s) :
    ∃ p, place D p = Y ∧ placeScale D q t p = s := by
  rcases h with ⟨hl,he⟩|⟨v,hv,hl⟩
  · rcases hl with h|h
    · exact ⟨(true,none),h.symm,he.symm⟩
    · exact ⟨(false,none),h.symm,he.symm⟩
  · rcases hl with ⟨h,he⟩|⟨h,he⟩
    · exact ⟨(true,some ⟨v,hv⟩),h.symm,he.symm⟩
    · exact ⟨(false,some ⟨v,hv⟩),h.symm,he.symm⟩

theorem vector_in {g : V → ℝ} (h : D.Coefficient d g) :
    ∃ a, vector D d a = g := by
  rcases h with rfl|rfl
  · exact ⟨true,rfl⟩
  · exact ⟨false,rfl⟩

structure Sites (D : Task V k) (d : ℕ) (q t : ℝ) : Prop where
  expander : Expander D.J d
  size : (verts D.J).card ≤ n0 d
  sets : ∀ Y s, D.Region q t Y s → Y ⊆ verts D.J ∧
    (Y.card : ℝ) ≤ 2*s ∧ L4 d ^ 5 ≤ s

noncomputable def zone (X Y : Finset V) (a : Bool) :=
  if a then Y ∩ X else Y

theorem Sites.line (h : Sites D d q t) (hd : Pool.Large d)
    (X : Finset V) (p : Place D) (a b : Bool) :
    TagTest.Vector (zone X (place D p) b)
      (TagTest.restrict (zone X (place D p) b) (vector D d a)) (placeScale D q t p) (L2 d^12) := by
  obtain ⟨hu,hs,_⟩ := h.sets _ _ (places D q t p)
  have he : zone X (place D p) b ⊆ place D p := by
    unfold zone
    split
    · exact inter_subset_left
    · exact Subset.refl _
  have hh := vector_expander hd.regular h.expander (he.trans hu)
    ((Nat.cast_le.mpr (card_le_card he)).trans hs)
  cases a
  · exact hh.2
  · exact hh.1

abbrev Topics (D : Task V k) (I : Type u) :=
  I × Place D × Bool × Bool

variable {I : Type u} [Fintype I]

theorem Sites.frequency (h : Sites D d q t) (hd : Pool.Large d) (hi : Fintype.card I ≤ d) :
    (Fintype.card (Topics D I) : ℝ) ≤ width (L4 d) := by
  have hh : (6:ℝ) ≤ L2 d ^ 2000 :=
    (show (6:ℝ) ≤ 16 by norm_num).trans (hd.regular.scale.trans
      (le_self_pow₀ hd.regular.one (by decide)))
  have he : 2 ≤ n0 d := by
    refine le_trans ?_ hd.dom
    exact_mod_cast hd.four.trans (scale_range hd).high
  apply le_trans _ (scale_width hd (n := 6) (by exact_mod_cast hh))
  simp only [Topics,Place,Fintype.card_prod,Fintype.card_bool,Fintype.card_option,
    Fintype.card_coe]
  have hx : (verts D.J).card + 1 ≤ n0 d * n0 d :=
    (show (verts D.J).card + 1 ≤ n0 d * 2 by have := h.size; omega).trans
      (Nat.mul_le_mul_left _ he)
  rw [← Nat.cast_pow]
  apply Nat.cast_le.mpr
  have ha := Nat.mul_le_mul (hi.trans hd.dom) (Nat.mul_le_mul (Nat.mul_le_mul he hx)
    (Nat.mul_le_mul he he))
  exact ha.trans_eq (by ring)

end LinearArboricity.Fragments
