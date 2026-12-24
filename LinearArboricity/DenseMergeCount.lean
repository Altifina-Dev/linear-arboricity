import LinearArboricity.DenseMerge

/-! Accounting for the final switches. A spent interval is represented
by its first pivot. It cannot be used a second time. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {Q P W X : Finset (Cell n)} {A : Board q n} {i : Fin q}
    {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {μ δ : ℝ} {g : Job n → Label n}
    {C : Allocation q n} {x y : V} {p : Fin q → V → V} {t : ℕ}
    {S : Finset (Pivot n)} {s : Pivot n} {z z' : Label n}

def mergeLoad (t : ℕ) := t + 10 + 10 * (231 * t)

structure MergeBudget (W : Finset (Cell n)) (m t : ℕ) : Prop where
  positive : 0 < t
  total : 2311 * W.card ≤ t * t
  sparse : ∀ l, (slice W l).card ≤ t
  margin : 200 * (mergeLoad t + 2 * t) < m

lemma WithRuns.budget (h : WithRuns H f T I F ω g P W m μ δ C)
    (hs : RouteScale m μ δ) (hd : δ ≤ 1 / 1000000000000000000) :
    ∃ t, MergeBudget W m t := by
  let t := ⌊300000000000 * δ * m⌋₊
  have ht : (t : ℝ) ≤ 300000000000 * δ * m := Nat.floor_le (by linarith only [hs.wide])
  have hl : 300000000000 * δ * m < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hp : (0 : ℝ) < t := by linarith only [hs.wide, hl]
  have hg : 280000000000 * δ * m ≤ (t : ℝ) := by linarith only [hs.wide, hl]
  refine ⟨t, by exact_mod_cast hp, ?_, fun l => by exact_mod_cast (h.sparse l).trans hg, ?_⟩
  · have hn : 0 ≤ μ * (m : ℝ) ^ 2 := mul_nonneg hs.positive.le (sq_nonneg _)
    have hh : 2311 * (W.card : ℝ) ≤ (t : ℝ) * t := by
      linarith only [hn, h.total, mul_le_mul_of_nonneg_right hs.gap (sq_nonneg (m : ℝ)),
        pow_le_pow_left₀ (by linarith only [hs.wide] : 0 ≤ 280000000000 * δ * m) hg 2]
    exact_mod_cast hh
  · have hh : 200 * ((mergeLoad t : ℝ) + 2 * t) < m := by
      unfold mergeLoad
      push_cast
      linarith only [hs.wide, ht, mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg m)]
    exact_mod_cast hh

structure Spent (W X : Finset (Cell n)) (t : ℕ) (S : Finset (Pivot n)) : Prop where
  subset : W ⊆ X
  origins : ∀ s ∈ S, s.2.2 ∈ W
  total : X.card ≤ W.card + 10 * S.card
  cap : ∀ l, (slice X l).card ≤ t + 10 + 10 * (pivotsOn S l).card

omit [NeZero n] in
lemma MergeBudget.start (h : MergeBudget W m t) : Spent W W t ∅ := by
  refine ⟨Subset.refl _, by simp, by simp, ?_⟩
  intro l
  exact (h.sparse l).trans (by omega)

omit [NeZero n] in
lemma Spent.size (h : Spent W X t S) : S.card ≤ 231 * W.card := by
  have hs : S ⊆ ((univ : Finset Batch) ×ˢ ((univ : Finset (Fin 21)) ×ˢ W)) :=
    fun s hs => mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, h.origins s hs⟩⟩
  refine (card_le_card hs).trans ?_
  simp [Batch]
  omega

omit [NeZero n] in
lemma Spent.capacity (h : Spent W X t S) (hb : MergeBudget W m t) :
    Capacity X t t (mergeLoad t) := by
  refine ⟨hb.positive, ?_, ?_⟩
  · have hh := h.size
    have hc := h.total
    have ht := hb.total
    omega
  · intro l
    have he := pivotsOn_bound h.origins l
    have hh := hb.sparse l
    have hc := h.cap l
    unfold mergeLoad
    omega

def mergeMarks (s : Pivot n) (z z' : Label n) := s.extra z ∪ s.extra z'

lemma Spent.insert (h : Spent W X t S) (hs : s ∉ S) (hw : s.2.2 ∈ W)
    (hz : z ∉ avoidSwitch X t s.ink.2 s.row) (hz' : z' ∉ avoidSwitch X t s.ink.2 s.row) :
    Spent W (X ∪ mergeMarks s z z') t (insert s S) := by
  have he : (mergeMarks s z z').card ≤ 10 :=
    (card_union_le _ _).trans (Nat.add_le_add (five_card _ _ _) (five_card _ _ _))
  have hh : Changes X (mergeMarks s z z') t (fun l => read l.1 s.2.2 = l.2) :=
    (five_changes hz).add (five_changes hz')
  refine ⟨h.subset.trans subset_union_left, ?_, ?_, ?_⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact hw
    · exact h.origins _ hu
  · rw [card_insert_of_notMem hs]
    refine (card_union_le _ _).trans ((Nat.add_le_add h.total he).trans ?_)
    omega
  · intro l
    refine hh.cap he (h.cap l) (Nat.mul_le_mul_left _
      (card_le_card (pivotsOn_mono (subset_insert _ _) l))) ?_
    intro hl
    have hi := pivotsOn_increases (disjoint_singleton_left.mpr hs)
      (used_pivot (mem_singleton_self _) hl)
    rw [union_comm, singleton_union] at hi
    omega

end LinearArboricity.Dense.Template
