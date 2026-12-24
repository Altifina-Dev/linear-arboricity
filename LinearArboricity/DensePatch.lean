import LinearArboricity.DenseSquare

/-! A partial change of colors. Changes on disjoint sets of pivots
can be combined by taking a union, and their degree changes add. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q n : ℕ} [NeZero n] {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {i : Fin q} {x : V} {s : Pivot n}

structure Patch (q n : ℕ) where
  domain : Finset (Pivot n)
  assign : Allocation q n

namespace Patch

variable {X Y : Patch q n}

noncomputable def empty (f : Frame U q n) (ω : Placement n) : Patch q n := ⟨∅, originalPaint f ω⟩

noncomputable def add (X Y : Patch q n) : Patch q n :=
  ⟨X.domain ∪ Y.domain, fun t => if t ∈ X.domain then X.assign t else Y.assign t⟩

noncomputable def total (X : Patch q n) (f : Frame U q n) (ω : Placement n) : Allocation q n :=
  fun s => if s ∈ X.domain then X.assign s else s.paint f ω

noncomputable def effect (X : Patch q n) (f : Frame U q n) (ω : Placement n)
    (p : V → Fin q → ℤ) := ∑ s ∈ X.domain, gain f ω p s (X.assign s)

omit [Fintype V] [NeZero n] in
lemma add_left (hs : s ∈ X.domain) (Y : Patch q n) : (X.add Y).assign s = X.assign s := if_pos hs

omit [Fintype V] [NeZero n] in
lemma add_right (h : Disjoint X.domain Y.domain) (hs : s ∈ Y.domain) :
    (X.add Y).assign s = Y.assign s := if_neg (disjoint_right.mp h hs)

omit [Fintype V] [NeZero n] in
lemma effect_add (h : Disjoint X.domain Y.domain) (p : V → Fin q → ℤ) :
    (X.add Y).effect f ω p = X.effect f ω p + Y.effect f ω p := by
  unfold effect
  rw [show (X.add Y).domain = X.domain ∪ Y.domain from rfl, sum_union h]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun _ hs => by rw [add_left hs])
    (sum_congr rfl fun _ hs => by rw [add_right h hs])

lemma difference (hc : Nat.Coprime n 30) (h : X.domain ⊆ presentPivots H f ω) :
    ((colored H f ω (X.total f ω) i).degree x : ℤ) - (strips H f ω i).degree x =
      X.effect f ω (testAt x i) := by
  rw [degree_difference hc, ← sum_subset h (fun s _ hs => by
    rw [total, if_neg hs, gain_original])]
  exact sum_congr rfl fun s hs => by rw [total, if_pos hs]

end Patch

end LinearArboricity.Dense.Template
