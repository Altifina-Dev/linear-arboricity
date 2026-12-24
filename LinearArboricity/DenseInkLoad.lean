import LinearArboricity.DenseArrowLoad

/-! The walk color is one of the two colors of its request. Summing
the net change with a color indicator bounds the incoming requests by
the outgoing requests and the original deficits. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

open Polygon

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ}
    {L : Fin q → SimpleGraph V} {r : Fin q → V → ℕ} {f : Frame U q n}
    {B : Book L r} {μ δ : ℝ} {ω : Placement n} {P Q : Finset (Cell n)}

lemma Bounded.original_load (hb : Bounded f B m μ δ) (ω : Placement n) (c : Label n)
    (i : Requests L r → Fin q) (hi : ∀ e, i e = source e ∨ i e = B.dest e) :
    ((univ.filter fun e => ((f.placed ω).inks (i e)).2 = c).card : ℝ) ≤ 1936 * δ * m := by
  let A := fun j => univ.filter fun e : Requests L r =>
    source e = f.paint ω j c ∨ B.dest e = f.paint ω j c
  have hs : (univ.filter fun e => ((f.placed ω).inks (i e)).2 = c) ⊆ univ.biUnion A := by
    intro e he
    have hc := (mem_filter.mp he).2
    have hh : i e = f.paint ω ((f.placed ω).inks (i e)).1 c := by
      apply (f.placed ω).inks.injective
      rw [f.placed_paint]
      exact Prod.ext rfl hc
    exact mem_biUnion.mpr ⟨_, mem_univ _, mem_filter.mpr ⟨mem_univ _,
      (hi e).imp (fun h => h.symm.trans hh) (fun h => h.symm.trans hh)⟩⟩
  have hc := (card_le_card hs).trans card_biUnion_le
  calc
    _ ≤ ∑ j, ((A j).card : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ _ : Batch, (176 * δ * m) := sum_le_sum (fun j _ => (hb.at_color (f.paint ω j c)).2)
    _ = _ := by simp [Batch]; ring

namespace Plan

variable (D : Plan f ω P B m μ δ) (R : Rotor D.polygons)
  (z : Triple (Requests L r) → Label n)

noncomputable def toInk (a : Arrow (Requests L r)) :=
  (f.placed ω).inks (D.changeAt R z a).toColor

noncomputable def walkUses (c : Label n) :=
  (arrows D.polygons).filter fun a => (D.atInk R z a).2 = c ∨ (D.toInk R z a).2 = c

lemma destination_count (c : Label n) :
    ((arrows D.polygons).filter fun a => (D.toInk R z a).2 = c).card ≤
      ((arrows D.polygons).filter fun a => (D.atInk R z a).2 = c).card +
      (univ.filter fun e => ((f.placed ω).inks (B.dest e)).2 = c).card := by
  have he := D.net R z (fun _ i => if ((f.placed ω).inks i).2 = c then 1 else 0)
  simp only [delta, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at he
  unfold toInk atInk
  omega

lemma walk_load (hs : Sites D Q z) (hb : Bounded f B m μ δ) (c : Label n) :
    ((D.walkUses R z c).card : ℝ) ≤ 139392 * δ * m := by
  let A := (arrows D.polygons).filter fun a => (D.atInk R z a).2 = c
  let C := (arrows D.polygons).filter fun a => (D.toInk R z a).2 = c
  let X := univ.filter fun e : Requests L r => ((f.placed ω).inks (source e)).2 = c
  let Y := univ.filter fun e => ((f.placed ω).inks (B.dest e)).2 = c
  have ha : A.card ≤ X.card + 11 * (slice Q (none, c)).card := by
    have hh := source_count hs R (· = c)
    convert hh using 1
    · congr 1
      ext a
      simp only [A, mem_filter]
    · refine congrArg₂ (· + ·) ?_ (congrArg (11 * ·) ?_)
      · congr 1
        ext e
        simp only [X, mem_filter]
      · congr 1
        ext x
        simp only [slice, mem_filter, read]
  have hc : C.card ≤ A.card + Y.card := D.destination_count R z c
  have hw : (D.walkUses R z c).card ≤ A.card + C.card := by
    refine le_trans ?_ (card_union_le _ _)
    apply card_le_card
    intro a ha
    obtain ⟨ha, he⟩ := mem_filter.mp ha
    exact mem_union.mpr (he.imp (fun h => mem_filter.mpr ⟨ha, h⟩)
      (fun h => mem_filter.mpr ⟨ha, h⟩))
  have hx : (X.card : ℝ) ≤ 1936 * δ * m :=
    hb.original_load ω c _ (fun _ => Or.inl rfl)
  have hy : (Y.card : ℝ) ≤ 1936 * δ * m :=
    hb.original_load ω c _ (fun _ => Or.inr rfl)
  have hh : ((D.walkUses R z c).card : ℝ) ≤
      X.card + X.card + Y.card + (22 : ℝ) * (slice Q (none, c)).card := by
    exact_mod_cast (show (D.walkUses R z c).card ≤
      X.card + X.card + Y.card + 22 * (slice Q (none, c)).card by omega)
  linarith only [hh, hx, hy, hs.sparse (none, c)]

end Plan

end LinearArboricity.Dense.Template
