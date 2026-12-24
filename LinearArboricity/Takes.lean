import LinearArboricity.RealValues

/-! Any rounding that fixes the integral values inherits the
potential and the two ordinary upper bounds. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential Scale

universe u

variable {V C : Type u} [Fintype V] [Fintype C] {G H : SimpleGraph V}
    {D K : ℕ} {a : V → V → ℕ} {E : Finset (Sym2 V)}
    {x y v : V} {e : Sym2 V}

variable {F : SimpleGraph C} {ι : C → V} {X : Finset V} {n : C → ℝ} {i j : C}

variable {P : Finset (Sym2 V)} {B : Finset ↥P} {z u : Sym2 V → Bool}
    {α : ℝ} {w : C → ℝ} {f : Sym2 V → ℝ}

variable {m k : ℝ} {g l : ℕ} {b : Bool} {Y : Finset (Sym2 V)}

structure Takes (E Y : Finset (Sym2 V)) (B : Finset ↥P) (f : Sym2 V → ℝ)
    (b : Bool) : Prop where
  subset : Y ⊆ E
  stays : ∀ e ∈ Y, e ∉ B.image Subtype.val
  fixed : ∀ e ∈ Y, f e ≠ flag (!b)

omit [Fintype V] in
theorem Takes.follows (hy : Takes E Y B f b) (hf : ∀ e, z e = false → f e = flag (u e)) :
    Follows Y E z u b := by
  intro e he
  refine ⟨hy.subset he,?_⟩
  by_cases hz : z e = true
  · exact Or.inl hz
  have hh := hy.fixed e he
  rw [hf e (by simpa using hz)] at hh
  right
  by_contra hn
  exact hh (congrArg flag (by cases b <;> cases h : u e <;> simp_all))

omit [Fintype V] in
theorem Follows.inter [DecidableEq (Sym2 V)] {R : Finset (Sym2 V)} (h : Follows Y E z u b) :
    Follows (R ∩ Y) (R ∩ E) z u b := by
  intro e he
  obtain ⟨hr,hy⟩ := mem_inter.mp he
  exact ⟨mem_inter.mpr ⟨hr,(h _ hy).1⟩,(h _ hy).2⟩

structure Preserved (G H : SimpleGraph V) (D : ℕ) (a : V → V → ℕ)
    (E : Finset (Sym2 V)) (F : SimpleGraph C) (ι : C → V) (X : Finset V) (n : C → ℝ)
    (g l : ℕ) (m k α : ℝ) (Y : Finset (Sym2 V)) (b : Bool) : Prop where
  allowed : Allowed H Y D g (l+1) m (share α b * k)
  outward : ∀ p, ((rows G H D a Y p).card : ℝ) ≤
    (share α b + 2/log D^2)*(rows G H D a E p).card + log D^199
  blocked : ∀ i, (((obstructed F ι X i) ∩ Y).card : ℝ) ≤
    share α b*(obstructed F ι X i).card + n i/log D^2

end LinearArboricity.Splitting
