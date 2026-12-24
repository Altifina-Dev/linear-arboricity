import LinearArboricity.FlexLower

/-! Local orientations for the graph of copies. Every walk in a
selected subgraph stays in the corresponding ball of the parent. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential

universe u

variable {V J I : Type u} [Fintype V] [Fintype J] [Fintype I] {F : SimpleGraph V}
    {h n : V → ℝ} {S : V → Finset J} {R : I → Finset J} {D K : ℕ} {a c x : ℝ}

variable {A : V → V → J} {U : Finset V} {T : V → Finset J} {z : J → Bool}

open Scale

theorem copy_balls {H : SimpleGraph V} (hs : H ≤ F) (h : V → ℝ) (i : V) :
    Balls (walk H h) (Body.ball F i) := by
  constructor
  · intro l k hl y hy
    obtain ⟨hu,p,hp⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hu,p,hp.trans hl⟩
  · intro l x hx y hy
    have he : H.Adj x y := by
      by_contra hn
      simp [walk,hn] at hy
    obtain ⟨_,p,hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,p.append (.cons (hs he) .nil),by simpa using hp⟩

def SparseCopies (F : SimpleGraph V) (n : V → ℝ) (D : ℕ) : Prop :=
  ∀ x, ∃ O : V → V → Prop,
    (∀ i ∈ Body.ball F x (time D), ∀ j ∈ Body.ball F x (time D), F.Adj i j →
      (O i j ↔ ¬ O j i)) ∧
    ∀ i ∈ Body.ball F x (time D),
      ((((Body.ball F x (time D)).filter (O i)) ∩ F.neighborFinset i).card : ℝ) ≤
        n i * exp (-(base D)^2/2)

theorem sparse_fraction {r m t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hh : m/(2*x^500) ≤ t) (ha : r ≤ m * exp (-log x ^ 2/2)) :
    r * (1/t) ≤ 2*x^500 * exp (-log x ^ 2/2) := by
  rw [← mul_div_assoc,mul_one,div_le_iff₀ ht]
  rw [div_le_iff₀ (by positivity)] at hh
  linarith only [ha,mul_le_mul_of_nonneg_right hh (exp_pos (-log x ^ 2/2)).le]

theorem SparseCopies.spread {H : SimpleGraph V} (a : SparseCopies F n D)
    (g : Growth (40 * (20 * Transfer.r0 + 1000)) D) (hs : H ≤ F)
    (hf : Flexible H h) (hh : ∀ i, n i/(2*log D^500) ≤ h i)
    (hd : ∀ i, h i ≤ D) (x y : V) :
    steps (walk H h) (time D) x y ≤ 1 / (D : ℝ)^(20*Transfer.r0) := by
  obtain ⟨O,ho,hb⟩ := a x
  apply Diffusion.spread g (copy_balls hs h x) hf.chain O _ _
    (mem_filter.mpr ⟨mem_univ _, .nil, by simp⟩) (hf.unit x) (hd y)
  · intro i hi j hj he
    exact ho i hi j hj (hs (of_not_not fun h => he (by simp [walk,h])))
  · intro i hi
    rw [walk_sum]
    apply sparse_fraction (zero_lt_one.trans g.log_degree) (hf.pos i) (hh i)
    apply le_trans _ (hb i hi)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro j hj
    exact mem_inter.mpr ⟨(mem_inter.mp hj).1,(mem_neighborFinset _ _ _).mpr
      (hs ((mem_neighborFinset _ _ _).mp (mem_inter.mp hj).2))⟩

end LinearArboricity.Splitting
