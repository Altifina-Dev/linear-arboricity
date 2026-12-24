import LinearArboricity.Packets

/-! Initial blocked neighbors on either copy. -/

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

theorem Projection.obstacles (h : Projection H E F ι) (hh : H ≤ G) (X : Finset V) (i : C) :
    (obstructed F ι X i).card ≤ degIn G X (ι i) := by
  apply card_image_le.trans
  apply card_le_card_of_injOn ι
  · intro j hj
    obtain ⟨he,hj⟩ := mem_filter.mp hj
    exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr
      (hh (h.graph _ _ ((mem_neighborFinset _ _ _).mp he))),hj⟩
  · intro j hj k hk he
    exact h.unique j i k i ((mem_neighborFinset _ _ _).mp (mem_filter.mp hj).1).symm
      ((mem_neighborFinset _ _ _).mp (mem_filter.mp hk).1).symm he rfl

theorem initial_obstacles {A : Finset (Finset V)} {L M : SimpleGraph V}
    (h : Cover.Initial G A D L M X) (hg : G.IsRegularOfDegree D)
    (d : Transfer.Large K D) (v : V) :
    (degIn G X v : ℝ) ≤ 2*log D^8 := by
  have hh := h.blocked (G.neighborFinset v) (mem_union_right A
    (mem_image.mpr ⟨v,mem_univ _,rfl⟩))
  rw [card_neighborFinset_eq_degree,hg v,div_self d.cover.pos.ne',one_add_one_eq_two] at hh
  exact hh

theorem Projection.few {A : Finset (Finset V)} {L M : SimpleGraph V}
    (h : Projection H E F ι) (hh : H ≤ G)
    (hi : Cover.Initial G A D L M X) (hg : G.IsRegularOfDegree D)
    (d : Transfer.Large K D) (hn : ∀ i, log D ^ 1100 ≤ n i) (i : C) :
    ((obstructed F ι X i).card : ℝ) ≤ n i / 64 := by
  apply le_trans (Nat.cast_le.mpr (h.obstacles hh X i))
  apply le_trans (initial_obstacles hi hg d _)
  have hl := d.log
  have hh' := pow_le_pow_right₀ (by linarith : 1 ≤ log D) (show 9 ≤ 1100 by decide)
  have ht := mul_le_mul_of_nonneg_right hl (show 0 ≤ log D ^ 8 by positivity)
  linarith only [ht,hh',hn i,show 0 ≤ log D ^ 8 by positivity]

end LinearArboricity.Splitting
