import LinearArboricity.DenseInterchanges

/-! Any assignment of colors to the present pivots gives an edge
partition between layers. The original assignment is the template. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} {U : Finset V} {q n : ℕ} {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {s t : Pivot n} {d e : Bool} {i : Fin q} {x y : V}

lemma level_unique {k l} (hx : level k d = level l e)
    (hy : level k (!d) = level l (!e)) : k = l ∧ d = e := by
  cases d <;> cases e <;> simp [level, Fin.ext_iff] at * <;> omega

lemma Pivot.unique (hc : Nat.Coprime n 30) [NeZero n] (hs : s.present H f ω)
    (hx : s.vertex f ω d = t.vertex f ω e) (hy : s.vertex f ω (!d) = t.vertex f ω (!e)) :
    s = t ∧ d = e := by
  have ha := (s.present_iff d).mp hs
  have hb : (strips H f ω (t.paint f ω)).Adj (s.vertex f ω d) (s.vertex f ω (!d)) := by
    rw [hx, hy]
    have hh := ha.1.1.1
    rw [hx, hy] at hh
    exact strips_strand.mpr ⟨hh, level_step _ _, rfl⟩
  have hi := ((strips_unique hc H f ω _ _).mp ha.1).unique ha hb
  have hj : s.1 = t.1 := (paint_inj hi).1
  have hz : s.2.2 = t.2.2 := by
    rw [← s.owner_eq f ω d, hx, hi, t.owner_eq]
  have h₁ := congrArg (Template.site f) hx
  have h₂ := congrArg (Template.site f) hy
  rw [s.site, t.site, layer, layer, hj] at h₁ h₂
  obtain ⟨hk, he⟩ := level_unique ((order _).injective h₁) ((order _).injective h₂)
  exact ⟨Prod.ext hj (Prod.ext hk hz), he⟩

abbrev Allocation (q n : ℕ) := Pivot n → Fin q

noncomputable def originalPaint (f : Frame U q n) (ω : Placement n) : Allocation q n :=
  fun s => s.paint f ω

def colored (H : SimpleGraph V) (f : Frame U q n) (ω : Placement n)
    (C : Allocation q n) (i : Fin q) : SimpleGraph V where
  Adj x y := ∃ s : Pivot n, s.present H f ω ∧ C s = i ∧
    ∃ d : Bool, s.vertex f ω d = x ∧ s.vertex f ω (!d) = y
  symm _ _ := by
    rintro ⟨s, hs, hi, d, rfl, rfl⟩
    exact ⟨s, hs, hi, !d, rfl, by rw [Bool.not_not]⟩
  loopless _ := by
    rintro ⟨s, hs, _, d, rfl, he⟩
    exact ((s.present_iff d).mp hs).ne he.symm

lemma colored_le (H : SimpleGraph V) (f : Frame U q n) (ω : Placement n)
    (C : Allocation q n) (i : Fin q) : colored H f ω C i ≤ between H f := by
  rintro x y ⟨s, hs, _, d, rfl, rfl⟩
  exact ((s.present_iff d).mp hs).1

lemma colored_original (H : SimpleGraph V) (f : Frame U q n) (ω : Placement n) :
    colored H f ω (originalPaint f ω) = strips H f ω := by
  funext i
  ext x y
  constructor
  · rintro ⟨s, hs, rfl, d, rfl, rfl⟩
    exact (s.present_iff d).mp hs
  · intro h
    obtain ⟨s, d, rfl, rfl, rfl⟩ := pivot_exists h
    exact ⟨s, (s.present_iff d).mpr h, rfl, d, rfl, rfl⟩

variable [NeZero n]

lemma colored_unique (hc : Nat.Coprime n 30) (H : SimpleGraph V) (f : Frame U q n)
    (ω : Placement n) (C : Allocation q n) (x y : V) :
    (between H f).Adj x y ↔ ∃! i, (colored H f ω C i).Adj x y := by
  constructor
  · intro h
    obtain ⟨i, hi, _⟩ := (strips_unique hc H f ω x y).mp h
    obtain ⟨s, d, rfl, rfl, rfl⟩ := pivot_exists hi
    have hs := (s.present_iff d).mpr hi
    refine ⟨_, ⟨s, hs, rfl, d, rfl, rfl⟩, ?_⟩
    rintro j ⟨t, ht, rfl, e, hx, hy⟩
    exact congrArg C (Pivot.unique hc ht hx hy).1
  · rintro ⟨i, hi, _⟩
    exact colored_le _ _ _ _ _ hi

lemma Pivot.colored_iff (hc : Nat.Coprime n 30) (C : Allocation q n) :
    (colored H f ω C i).Adj (s.vertex f ω d) (s.vertex f ω (!d)) ↔ s.present H f ω ∧ C s = i := by
  constructor
  · rintro ⟨t, ht, rfl, e, hx, hy⟩
    obtain ⟨rfl, rfl⟩ := Pivot.unique hc ht hx hy
    exact ⟨ht, rfl⟩
  · rintro ⟨hs, rfl⟩
    exact ⟨s, hs, rfl, d, rfl, rfl⟩

end LinearArboricity.Dense.Template
