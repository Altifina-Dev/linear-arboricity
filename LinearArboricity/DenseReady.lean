import LinearArboricity.DenseInternal

/-! Initial forests. The within-layer matching avoids the support and
the partial forest in its color. Thus after adding it the hypotheses
for inserting the formal edge still hold. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
  {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {p : Fin q → V → V} {μ δ : ℝ} {f : Frame U q n}
  {ω : Placement n} {P : Finset (Cell n)} {g : Job n → Label n}
  {x y : V} {i : Fin q}

omit [NeZero n] in
lemma ordinary_of_nonspecial (hx : x ∈ f.layers) (h : x ∉ special U (U \ f.layers) T I F i) :
    x ∉ T i ∪ I i ∧ (F i).degree x = 0 := by
  have hh : x ∈ U \ (U \ f.layers) :=
    mem_sdiff.mpr ⟨f.subset hx, fun h => (mem_sdiff.mp h).2 hx⟩
  have hn : ¬(x ∈ T i ∪ I i ∨ 0 < (F i).degree x) :=
    fun h' => h (mem_filter.mpr ⟨hh, h'⟩)
  exact ⟨(not_or.mp hn).1, Nat.eq_zero_of_not_pos (not_or.mp hn).2⟩

lemma Rerouted.ordinary_edge (hr : Rerouted H f T I F ω m μ δ P g)
    (h : (internal H f T I F ω g i).Adj x y) :
    x ∈ f.layers ∧ x ∉ T i ∪ I i ∧ (F i).degree x = 0 := by
  have hx := (insideLayer_le f H (internal_le _ _ _ _ _ _ _ i h)).2.1
  exact ⟨hx, ordinary_of_nonspecial hx (hr.avoids h)⟩

lemma Rerouted.ready (hr : Rerouted H f T I F ω m μ δ P g)
    (hp : Prepared H U T I p m n μ f F) (i : Fin q) :
    EndsReady (F i ⊔ internal H f T I F ω g i) (U \ f.layers) (T i) (I i) := by
  let K := internal H f T I F ω g i
  change EndsReady (F i ⊔ K) _ _ _
  generalize hJ : F i ⊔ K = J
  have hAdj (x y) : J.Adj x y ↔ (F i).Adj x y ∨ K.Adj x y := by rw [← hJ]; rfl
  have he := hp.colored.ready i
  have hzero (x) (hx : ¬ ∃ y, K.Adj x y) :
      J.neighborFinset x = (F i).neighborFinset x := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, hAdj]
    exact or_iff_left (show ¬ K.Adj x y from fun h => hx ⟨y, h⟩)
  have hid (x) (hx : x ∈ U \ f.layers) :
      J.neighborFinset x = (F i).neighborFinset x := by
    apply hzero
    rintro ⟨y, h⟩
    exact (mem_sdiff.mp hx).2 (hr.ordinary_edge h).1
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have hd : J.degree x = (F i).degree x := congrArg Finset.card (hid x hx)
    rw [hd]
    exact he.filled x hx
  · by_cases hh : ∃ y, K.Adj x y
    · obtain ⟨y, hy⟩ := hh
      obtain ⟨_, hn, hz⟩ := hr.ordinary_edge hy
      have ha (z) : ¬ (F i).Adj x z := fun h =>
        ((F i).degree_pos_iff_exists_adj x).mpr ⟨z, h⟩ |>.ne' <| hz
      have hN : J.neighborFinset x = K.neighborFinset x := by
        ext z
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, hAdj]
        exact or_iff_right (ha z)
      have hd : J.degree x = K.degree x := congrArg Finset.card hN
      rw [hd]
      exact ⟨hr.matching _ _, fun h => False.elim (hn h)⟩
    · have hd : J.degree x = (F i).degree x := congrArg Finset.card (hzero x hh)
      rw [hd]
      exact he.leaves x hx
  · have hd : degIn J (U \ f.layers) x = degIn (F i) (U \ f.layers) x := by
      rw [degIn, degIn, hid x hx]
    rw [hd]
    exact he.matching x hx

theorem Rerouted.formal (hr : Rerouted H f T I F ω m μ δ P g)
    (hp : Prepared H U T I p m n μ f F) (i : Fin q) (x) (hx : x ∈ T i) :
    IsLinearForest (addEdge (F i ⊔ internal H f T I F ω g i) x (p i x)) := by
  obtain ⟨hy, hn, _⟩ := hp.valid.pairs i x hx
  exact (hr.ready hp i).formal hx hy hn.symm

end LinearArboricity.Dense.Template
