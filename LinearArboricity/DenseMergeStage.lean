import LinearArboricity.DenseMergeChoice

/-! Choosing a component for the four switches. If the color is not
finished, two distinct components exist. At least one of them avoids
the starting vertices of at least half the strands. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {Q P W X : Finset (Cell n)} {A : Board q n} {i : Fin q}
    {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {μ δ : ℝ} {g : Job n → Label n}
    {C : Allocation q n} {x y : V} {p : Fin q → V → V} {t : ℕ}
    {S : Finset (Pivot n)} {s : Pivot n} {c a z z' : Label n} {j : Batch}

def openingStep (d : Bool) : Fin 21 := if d then 17 else 0

def StrandID.opening (b : StrandID n) (d : Bool) := b.pivot (openingStep d)

lemma FixedDegrees.two_components (h : FixedDegrees H f T I F ω g C)
    (hp : Prepared H U T I p m n μ f F) (hr : Rerouted H f T I F ω m μ δ P g)
    (hn : ¬OneComponent H f T I F ω g C) :
    ∃ i x y, 0 < (joined H f T I F ω g C i).degree x ∧
      0 < (joined H f T I F ω g C i).degree y ∧
      ¬(joined H f T I F ω g C i).Reachable x y := by
  unfold OneComponent at hn
  push Not at hn
  obtain ⟨i, x, hx, hn⟩ := hn
  obtain ⟨y, hy⟩ := hp.valid.nonempty i
  have hh := h.balance hp hr i y
  rw [if_pos (hp.valid.terms i hy), weight, if_pos hy,
    if_neg (disjoint_left.mp (hp.valid.disjoint i) hy)] at hh
  exact ⟨i, x, y, hx, by omega, hn _ hy⟩

lemma enough_away (hm : m = 2 * n)
    (hn : ¬(joined H f T I F ω g C (f.paint ω j c)).Reachable x y) :
    m ≤ 2 * (univ.filter (Away H f T I F ω g C x j c)).card ∨
    m ≤ 2 * (univ.filter (Away H f T I F ω g C y j c)).card := by
  have hh : univ ⊆ univ.filter (Away H f T I F ω g C x j c) ∪
      univ.filter (Away H f T I F ω g C y j c) := by
    intro z hz
    by_cases h : Away H f T I F ω g C x j c z
    · exact mem_union_left _ (mem_filter.mpr ⟨hz, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,
        fun hy => hn ((of_not_not h).trans hy.symm)⟩)
  have he := (card_le_card hh).trans (card_union_le _ _)
  rw [card_univ, label_card] at he
  omega

structure Stage (H : SimpleGraph V) (f : Frame U q n) (T I : Fin q → Finset V)
    (F : Fin q → SimpleGraph V) (ω : Placement n) (g : Job n → Label n)
    (W X : Finset (Cell n)) (t : ℕ) (C : Allocation q n) (S : Finset (Pivot n)) : Prop where
  degrees : FixedDegrees H f T I F ω g C
  free : OriginalOnFree H f ω C X
  runs : Runs H f T I F ω g C W
  spent : Spent W X t S
  changed : ∀ s ∈ S, C s ≠ s.paint f ω

structure Selection (H : SimpleGraph V) (f : Frame U q n) (T I : Fin q → Finset V)
    (F : Fin q → SimpleGraph V) (ω : Placement n) (g : Job n → Label n)
    (W X : Finset (Cell n)) (t : ℕ) (C : Allocation q n)
    (b : StrandID n) (d : Bool) (z z' : Label n) : Prop where
  reserved : b.2 ∈ W
  run : b.EndRun H f ω C d
  rows : ChosenRows H f T I F ω g C X t (b.vertex f ω (stop d)) b.1 b.2.1 b.2.2 z z'

namespace Stage

variable (h : Stage H f T I F ω g W X t C S)
include h

lemma select_at (hb : MergeBudget W m t) (hr : Rerouted H f T I F ω m μ δ P g)
    (hp : P ⊆ W) (hx : 0 < (joined H f T I F ω g C (f.paint ω j c)).degree x)
    (ha : m ≤ 2 * (univ.filter (Away H f T I F ω g C x j c)).card) :
    ∃ b d z z', Selection H f T I F ω g W X t C b d z z' := by
  obtain ⟨b, d, hm, hi, hs, he⟩ := h.runs _ x hx
  obtain ⟨hj, hc⟩ := paint_inj hi
  have hh : univ.filter (Away H f T I F ω g C x j c) ⊆
      univ.filter (Away H f T I F ω g C (b.vertex f ω (stop d)) b.1 b.2.1) := by
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    unfold Away
    rw [hj, hc]
    exact fun h => (mem_filter.mp hz).2 (he.trans h)
  obtain ⟨z, z', hz⟩ := h.spent.choose_rows hb hr (hp.trans h.spent.subset) h.free
    (ha.trans (Nat.mul_le_mul_left _ (card_le_card hh))) b.2.2
  exact ⟨b, d, z, z', hm, hs, hz⟩

theorem select (hb : MergeBudget W m t) (hr : Rerouted H f T I F ω m μ δ P g)
    (hp : Prepared H U T I p m n μ f F) (hw : P ⊆ W)
    (hn : ¬OneComponent H f T I F ω g C) :
    ∃ b d z z', Selection H f T I F ω g W X t C b d z z' := by
  obtain ⟨i, x, y, hx, hy, he⟩ := h.degrees.two_components hp hr hn
  obtain ⟨j, c, rfl⟩ := paint_exists f ω i
  exact (enough_away hp.width he).elim (h.select_at hb hr hw hx) (h.select_at hb hr hw hy)

lemma unspent {b : StrandID n} {d : Bool} (hr : b.EndRun H f ω C d) : b.opening d ∉ S := by
  intro hh
  have hb : StrandID.band d (openingStep d) := by cases d <;> norm_num [StrandID.band, openingStep]
  exact h.changed _ hh (hr _ hb).2

end Stage

end LinearArboricity.Dense.Template

/-! Termination of the final merging procedure. It suffices that the
four switches use up the chosen interval and preserve a run in every
component. In particular no count of components is needed. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {P W X : Finset (Cell n)} {A : Board q n} {i : Fin q}
    {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {μ δ : ℝ} {g : Job n → Label n}
    {C : Allocation q n} {p : Fin q → V → V} {t : ℕ} {S : Finset (Pivot n)}

structure Progress (H : SimpleGraph V) (f : Frame U q n) (T I : Fin q → Finset V)
    (F : Fin q → SimpleGraph V) (ω : Placement n) (g : Job n → Label n)
    (W X : Finset (Cell n)) (C D : Allocation q n)
    (b : StrandID n) (d : Bool) (z z' : Label n) : Prop where
  degrees : FixedDegrees H f T I F ω g D
  free : OriginalOnFree H f ω D (X ∪ mergeMarks (b.opening d) z z')
  runs : Runs H f T I F ω g D W
  spend : D (b.opening d) ≠ (b.opening d).paint f ω
  keep : ∀ s, C s ≠ s.paint f ω → D s ≠ s.paint f ω

def FourSwitches : Prop :=
  ∀ {V : Type u} [Fintype V] {m n q : ℕ} [NeZero n]
    {H : SimpleGraph V} {U : Finset V} {T I : Fin q → Finset V}
    {p : Fin q → V → V} {f : Frame U q n} {F : Fin q → SimpleGraph V}
    {ω : Placement n} {P W X : Finset (Cell n)} {g : Job n → Label n}
    {C : Allocation q n} {μ δ : ℝ} {t : ℕ} {b : StrandID n} {d : Bool} {z z' : Label n},
    Prepared H U T I p m n μ f F → Rerouted H f T I F ω m μ δ P g →
    P ⊆ W → W ⊆ X → FixedDegrees H f T I F ω g C → OriginalOnFree H f ω C X →
    Runs H f T I F ω g C W → Selection H f T I F ω g W X t C b d z z' →
    ∃ D, Progress H f T I F ω g W X C D b d z z'

theorem Stage.grow (h : Stage H f T I F ω g W X t C S)
    (hb : MergeBudget W m t) (hr : Rerouted H f T I F ω m μ δ P g)
    (hp : Prepared H U T I p m n μ f F) (hw : P ⊆ W)
    (hn : ¬OneComponent H f T I F ω g C) (hfour : FourSwitches.{u}) :
    ∃ D Y s, s ∉ S ∧ Stage H f T I F ω g W Y t D (insert s S) := by
  obtain ⟨b, d, z, z', hs⟩ := h.select hb hr hp hw hn
  obtain ⟨D, hd⟩ := hfour hp hr hw h.spent.subset h.degrees h.free h.runs hs
  have he := h.unspent hs.run
  refine ⟨D, _, b.opening d, he, hd.degrees, hd.free, hd.runs, h.spent.insert he
    hs.reserved hs.rows.first hs.rows.second, ?_⟩
  intro s hu
  rcases mem_insert.mp hu with rfl | hu
  · exact hd.spend
  · exact hd.keep _ (h.changed _ hu)

theorem Stage.finish (h : Stage H f T I F ω g W X t C S)
    (hb : MergeBudget W m t) (hr : Rerouted H f T I F ω m μ δ P g)
    (hp : Prepared H U T I p m n μ f F) (hw : P ⊆ W) (hfour : FourSwitches.{u}) :
    ∃ D, FixedDegrees H f T I F ω g D ∧ OneComponent H f T I F ω g D := by
  suffices hh : ∀ k : ℕ, ∀ {X C} {S : Finset (Pivot n)}, S.card + k = 231 * W.card →
      Stage H f T I F ω g W X t C S →
      ∃ D, FixedDegrees H f T I F ω g D ∧ OneComponent H f T I F ω g D from
    hh _ (Nat.add_sub_of_le h.spent.size) h
  intro k
  induction k with
  | zero =>
    intro X C S hk hs
    by_cases hn : OneComponent H f T I F ω g C
    · exact ⟨C, hs.degrees, hn⟩
    obtain ⟨D, Y, s, hu, hg⟩ := hs.grow hb hr hp hw hn hfour
    have hh := hg.spent.size
    rw [card_insert_of_notMem hu] at hh
    omega
  | succ k ih =>
    intro X C S hk hs
    by_cases hn : OneComponent H f T I F ω g C
    · exact ⟨C, hs.degrees, hn⟩
    obtain ⟨D, Y, s, hu, hg⟩ := hs.grow hb hr hp hw hn hfour
    exact ih (by rw [card_insert_of_notMem hu]; omega) hg

theorem runs_of_four (hfour : FourSwitches.{u}) : RunMerging.{u} := by
  let δ : ℝ := 1 / 1000000000000000000
  let μ : ℝ := δ ^ 2 / 150000
  have hd : 0 < δ := by norm_num [δ]
  have hμ : 0 < μ := by unfold μ; positivity
  have hg : 150000 * μ ≤ δ ^ 2 := by unfold μ; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  refine ⟨μ, δ, hμ, by norm_num [μ, δ], hd, by norm_num [δ], hg, N, ?_⟩
  intro V fV nV m n q hn hm H U T I p f F ω P W g C hp hr _ hc
  have hw : 2 ≤ δ * m :=
    ((div_lt_iff₀' hd).mp (hN.trans_le (Nat.cast_le.mpr hm))).le
  obtain ⟨t, hb⟩ := hc.budget ⟨hμ, by norm_num [δ], hw, hg⟩ le_rfl
  have hs : Stage H f T I F ω g W W t C ∅ :=
    ⟨hc.degrees, hc.free, hc.runs, hb.start, by simp⟩
  exact hs.finish hb hr hp hc.subset hfour

theorem layouts_of_four (h : FourSwitches.{u}) : TemplateLayouts.{u} :=
  layouts_of_runs (runs_of_four h)

theorem extension_of_four (h : FourSwitches.{u}) : DenseExtension.{u} :=
  extension_of_runs (runs_of_four h)

end LinearArboricity.Dense.Template
