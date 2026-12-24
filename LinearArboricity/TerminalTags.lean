import LinearArboricity.TagCount

/-! The terminal construction controls influences on positions. A tag
is one of these positions. Its support is supplied as a subset. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest

universe u v w z a

variable {E : Type u} {V : Type v} {J : Type w} {I : Type z} {W : Type a}
    [Fintype V] [Fintype I] [Fintype J] [Fintype W]
    {T : J → I → V → Finset E} {name : E → W} {bit : E → Bool}
    {k K b N : ℝ} {cap : J → ℝ}

variable {d D : ℕ}

noncomputable def lastCap (d : ℕ) (large : J → Prop) (j : J) : ℝ :=
  if large j then 2 else Scale.L2 d ^ 600 + 2

omit [Fintype W] in
theorem Distinct.terminal [Fintype E] [DecidableEq W]
    (h : Distinct T) (large : J → Prop) (hc : Fintype.card I * (2:ℝ) = K)
    (hp : 0 < K) (hr : ∀ i v, ∑ j, ((T j i v).card : ℝ) ≤ 2*2)
    (ha : ∀ w, (univ.filter fun e => name e = w).card ≤ d^D)
    (hl : ∀ j, large j → ∀ w, ((tagsAt T j).filter fun e => name e = w).card ≤ 2)
    (hs : ∀ j, ¬ large j → ∀ w,
      (((tagsAt T j).filter fun e => name e = w).card : ℝ) ≤ Scale.L2 d^600 + 2) :
    Law T name 2 K (lastCap d large) ((d : ℝ)^D) := by
  refine ⟨by norm_num,hc,hp,?_,hr,?_,?_⟩
  · intro j
    unfold lastCap
    split
    · norm_num
    · have := pow_nonneg (Real.exp_pos (Scale.base d ^ 2)).le 600
      unfold Scale.L2 Scale.E
      positivity
  · intro j w
    rw [h.each]
    unfold lastCap
    have he : (((tagsAt T j).filter fun e => name e = w).card : ℝ) ≤
        (if large j then 2 else Scale.L2 d^600 + 2) := by
      split
      · rename_i h'
        exact_mod_cast hl j h' w
      · rename_i h'
        exact hs j h' w
    convert he using 2
    congr 2
  · intro w
    rw [h.total]
    have he : ((tags T).filter fun e => name e = w).card ≤ d^D :=
      (card_le_card (filter_subset_filter _ (subset_univ _))).trans (ha w)
    have hh : (((tags T).filter fun e => name e = w).card : ℝ) ≤ (d:ℝ)^D := by
      exact_mod_cast he
    convert hh using 2
    congr 2

end LinearArboricity.Fragments
