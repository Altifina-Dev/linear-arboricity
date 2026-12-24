import LinearArboricity.DenseLast

/-! Source color loads of the augmented requests. The added requests
are injective in their batch and marked starting cell. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

open Polygon

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ}
    {L : Fin q → SimpleGraph V} {r : Fin q → V → ℕ} {f : Frame U q n}
    {B : Book L r} {μ δ : ℝ} {ω : Placement n} {P Q : Finset (Cell n)}

omit [Fintype V] in
lemma owner_label (f : Frame U q n) (ω : Placement n) (x : V) (i : Fin q) :
    (owner f ω x i).1 = ((f.placed ω).inks i).2 := by
  obtain ⟨j, c, rfl⟩ := paint_exists f ω i
  rw [owner_paint, f.placed_paint]

namespace Plan

variable {D : Plan f ω P B m μ δ} {R : Rotor D.polygons}
  {z : Triple (Requests L r) → Label n}

lemma source_count (hs : Sites D Q z) (R : Rotor D.polygons) (p : Label n → Prop) :
    ((arrows D.polygons).filter fun a => p (D.atInk R z a).2).card ≤
    (univ.filter fun e : Requests L r => p ((f.placed ω).inks (source e)).2).card +
      11 * (Q.filter fun x => p x.1).card := by
  let A := univ.filter fun e : Requests L r => p ((f.placed ω).inks (source e)).2
  let C := (arrows D.polygons).filter fun a => p (D.atInk R z a).2 ∧ ¬∃ e, a = retained e
  let W := (univ : Finset Batch) ×ˢ (Q.filter fun x => p x.1)
  let tag := fun a => ((D.atInk R z a).1, D.startCell R z a)
  have hc : C.card ≤ W.card := by
    refine card_le_card_of_injOn tag ?_ ?_
    · intro a ha
      obtain ⟨ha, hp, hn⟩ := mem_filter.mp ha
      have hh := (mem_sdiff.mp (fresh_start (R := R) hs ha hn)).1
      refine mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨hh, ?_⟩⟩
      change p (D.startCell R z a).1
      rw [startCell, owner_label]
      exact hp
    · intro a ha b hb he
      obtain ⟨ha, _, hn⟩ := mem_filter.mp ha
      obtain ⟨hb, _, hn'⟩ := mem_filter.mp hb
      have he' : D.startCell R z a = D.startCell R z b := congrArg Prod.snd he
      have h₁ : (D.atInk R z a).1 = (D.atInk R z b).1 :=
        congrArg (fun x : Batch × Cell n => x.1) he
      refine fresh_injective hs ha hb hn hn' he' ((f.placed ω).inks.injective
        (Prod.ext h₁ ?_))
      have hh := congrArg Prod.fst he'
      rwa [startCell, startCell, owner_label, owner_label] at hh
  have hw : W.card = 11 * (Q.filter fun x => p x.1).card := by simp [W, Batch]
  rw [← hw]
  refine le_trans ?_ ((card_union_le (A.image retained) C).trans
    (Nat.add_le_add card_image_le hc))
  apply card_le_card
  intro a ha
  obtain ⟨ha, hp⟩ := mem_filter.mp ha
  by_cases hn : ∃ e, a = retained e
  · obtain ⟨e, rfl⟩ := hn
    exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hp⟩))
  exact mem_union_right _ (mem_filter.mpr ⟨ha, hp, hn⟩)

lemma arrow_count (hs : Sites D Q z) (R : Rotor D.polygons) (hb : Bounded f B m μ δ) :
    ((arrows D.polygons).card : ℝ) ≤ 32155596 * μ * m ^ 2 := by
  have ha := source_count hs R (fun _ => True)
  simp only [filter_true, card_univ] at ha
  have hh : ((arrows D.polygons).card : ℝ) ≤ Fintype.card (Requests L r) +
      (11 : ℝ) * Q.card := by exact_mod_cast ha
  linarith only [hh, hs.total, hb.total]

end Plan

end LinearArboricity.Dense.Template
