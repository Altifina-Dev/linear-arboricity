import LinearArboricity.DenseResidual

/-! Edges between layers with their original template colors. For each
color, their only possible neighbors at a given vertex are its predecessor
and successor on a strand. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} {U : Finset V} {q n : ℕ} {H : SimpleGraph V}
  {f : Frame U q n} {ω : Placement n} {j : Batch} {c a b : Label n}
  {k l : Layer} {x y : V}

lemma strand_mem (f : Frame U q n) (ω : Placement n) (j : Batch)
    (c a : Label n) (k : Layer) : strand f ω j c a k ∈ f.layers := f.vertex_mem _ _ _ _

noncomputable def placement (f : Frame U q n) (ω : Placement n) (j : Batch)
    (c : Label n) : f.layers ≃ Point n :=
  (f.coords.trans (relabel (labels ω) j)).trans (coordinates (j, c))

lemma placement_strand (f : Frame U q n) (ω : Placement n) (j : Batch)
    (c a : Label n) (k : Layer) :
    placement f ω j c ⟨strand f ω j c a k, strand_mem f ω j c a k⟩ = (k, a) := by
  refine (congrArg (coordinates (j, c))
    (f.placed_vertex ω j (layer j k) (tag (parity k) c a))).trans ?_
  change coordinates (j, c) (order j k, tag (parity k) c a) = (k, a)
  simp only [coordinates, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  by_cases h : k.val % 2 = 0 <;> simp [toRow, tag, parity, h]

lemma strand_exists (hx : x ∈ f.layers) (ω : Placement n) (j : Batch) (c : Label n) :
    ∃ k a, strand f ω j c a k = x := by
  obtain ⟨k, a, he⟩ : ∃ k a, placement f ω j c ⟨x, hx⟩ = (k, a) :=
    ⟨(placement f ω j c ⟨x, hx⟩).1, (placement f ω j c ⟨x, hx⟩).2, rfl⟩
  exact ⟨k, a, congrArg Subtype.val ((placement f ω j c).injective
    ((placement_strand f ω j c a k).trans he.symm))⟩

lemma strand_inj (f : Frame U q n) (ω : Placement n) (j : Batch) (c a : Label n) :
    Function.Injective (strand f ω j c a) :=
  fun _ _ h => layer_inj j (place_layer h)

lemma paint_exists (f : Frame U q n) (ω : Placement n) (i : Fin q) :
    ∃ j c, f.paint ω j c = i := by
  obtain ⟨j, c, he⟩ : ∃ j c, (f.placed ω).inks i = (j, c) :=
    ⟨((f.placed ω).inks i).1, ((f.placed ω).inks i).2, rfl⟩
  exact ⟨j, c, (f.placed ω).inks.injective ((f.placed_paint ω j c).trans he.symm)⟩

def strips (H : SimpleGraph V) (f : Frame U q n) (ω : Placement n) (i : Fin q) :
    SimpleGraph V where
  Adj x y := (between H f).Adj x y ∧
    ∃ hx hy, ((f.placed ω).forest (labels ω) i).Adj ⟨x, hx⟩ ⟨y, hy⟩
  symm _ _ h := by
    obtain ⟨hh, hx, hy, ha⟩ := h
    exact ⟨hh.symm, hy, hx, ha.symm⟩
  loopless _ h := h.1.ne rfl

lemma strips_le (H : SimpleGraph V) (f : Frame U q n) (ω : Placement n) (i : Fin q) :
    strips H f ω i ≤ between H f := fun _ _ h => h.1

lemma strips_unique [NeZero n] (hc : Nat.Coprime n 30)
    (H : SimpleGraph V) (f : Frame U q n) (ω : Placement n) (x y : V) :
    (between H f).Adj x y ↔ ∃! i, (strips H f ω i).Adj x y := by
  constructor
  · intro h
    let u : (f.placed ω).layers := ⟨x, h.1.2.1⟩
    let v : (f.placed ω).layers := ⟨y, h.1.2.2⟩
    have hu : u ≠ v := fun he => h.ne (congrArg Subtype.val he)
    obtain ⟨i, hi, he⟩ := (((f.placed ω).partition hc (labels ω)).1.2.2 u v).mp hu
    refine ⟨i, ⟨h, u.property, v.property, hi⟩, ?_⟩
    rintro j ⟨_, _, _, hj⟩
    exact he j hj
  · rintro ⟨i, hi, _⟩
    exact hi.1

lemma strips_strand :
    (strips H f ω (f.paint ω j c)).Adj (strand f ω j c a k) (strand f ω j c b l) ↔
      H.Adj (strand f ω j c a k) (strand f ω j c b l) ∧ consecutive k l ∧ a = b := by
  have he {hx : strand f ω j c a k ∈ f.layers} {hy : strand f ω j c b l ∈ f.layers} :
      ((f.placed ω).forest (labels ω) (f.paint ω j c)).Adj
        ⟨strand f ω j c a k, hx⟩ ⟨strand f ω j c b l, hy⟩ ↔ (strandGraph c).Adj (k, a) (l, b) := by
    rw [Frame.forest, f.placed_paint]
    change (strandGraph c).Adj
      (placement f ω j c ⟨_, hx⟩)
      (placement f ω j c ⟨_, hy⟩) ↔ _
    rw [placement_strand, placement_strand]
  constructor
  · rintro ⟨hh, hx, hy, ha⟩
    refine ⟨hh.1.1, ?_⟩
    rcases (he (hx := hx) (hy := hy)).mp ha with hs | hi
    · exact hs
    · have hkl : k = l := hi.1
      subst l
      exact False.elim (hh.2 ⟨hh.1.1, layer j k, _, _, rfl, rfl⟩)
  · rintro ⟨hh, hs, hab⟩
    have hx := strand_mem f ω j c a k
    have hy := strand_mem f ω j c b l
    refine ⟨⟨⟨hh, hx, hy⟩, ?_⟩, hx, hy, (he (hx := hx) (hy := hy)).mpr (.inl ⟨hs, hab⟩)⟩
    rintro ⟨_, p, u, v, hu, hv⟩
    exact consecutive_ne hs (layer_inj j ((place_layer hu).symm.trans (place_layer hv)))

end LinearArboricity.Dense.Template
