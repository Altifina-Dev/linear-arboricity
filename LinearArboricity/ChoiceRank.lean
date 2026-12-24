import LinearArboricity.ChoiceBins

/-!
# The matching input for §6.1

In the application to §4, the paths form a matching. All triples with
the same label have the same weight. The controls involve only labels.
-/

open scoped Classical
open Finset SimpleGraph Real

namespace LinearArboricity.Cycles

universe u

variable {V : Type u} [Fintype V] {n b k : ℕ} {α κ h μ : ℝ} {M : SimpleGraph V}
    {L A T : Fin n → SimpleGraph V} {U : Finset V}

/-- Hypotheses of Lemma 6.1 specialized to the lists of §4. A triple is
a label j together with an edge of A j. Disjoint edge sets bound the
codegree of two ends by one. The field pair bounds the codegree of a label
and an end by two. All labels have weighted degree exactly μ. -/
structure RankData (M : SimpleGraph V) (A : Fin n → SimpleGraph V) (w : Fin n → ℝ)
    {I : Type u} [Fintype I] (C : I → Finset (Fin n)) (m : I → ℝ) (h μ : ℝ) : Prop where
  matching : ∀ x, M.degree x ≤ 1
  separate : Pairwise fun i j ↦ Disjoint (A i).edgeSet (A j).edgeSet
  ends : ∀ j x y, (A j).Adj x y → x ∈ M.support ∧ y ∈ M.support ∧ ¬M.Adj x y
  pair : ∀ j x, (A j).degree x ≤ 2
  weights : ∀ j, 0 ≤ w j ∧ w j ≤ 1
  labels : ∀ j, w j * (A j).edgeFinset.card = μ
  paths : ∀ x, ∑ j, w j * (A j).degree x ≤ μ
  scale : ∀ i, (C i).Nonempty → μ ≤ m i
  controls : ∀ i, ((C i).card : ℝ) ≤ 10 * m i
  lists : ∀ j, ((A j).edgeFinset.card : ℝ) ≤ exp h
  degree : ∀ x, ((∑ j, (A j).degree x : ℕ) : ℝ) ≤ exp h
  occurs : ∀ j, ((univ.filter fun i ↦ j ∈ C i).card : ℝ) ≤ exp h
  size : ∀ i, ((C i).card : ℝ) ≤ exp h

/-- Only this restricted case of the weighted matching lemma is used here. -/
def RankMatching : Prop :=
  ∃ H : ℝ, ∀ h μ : ℝ, H ≤ h → h^50 ≤ μ → μ ≤ exp h →
    ∀ (V : Type u) [Fintype V] [Nonempty V] (n : ℕ) (M : SimpleGraph V)
      (A : Fin n → SimpleGraph V) (w : Fin n → ℝ)
      (I : Type u) [Fintype I] (C : I → Finset (Fin n)) (m : I → ℝ),
      RankData M A w C m h μ → ∃ S B, Packing M A S B ∧
        ∀ i, ((S ∩ C i).card : ℝ) ≤ 2 * m i / h

theorem Lists.controls_occurs (l : Lists M L b α) (ht : ∀ j, T j ≤ L j) (j : Fin n) (k : ℕ) :
    (univ.filter fun i : V × Fin k ↦ j ∈ controls L T i.1 i.2.val).card ≤ 2 * b^2 * k := by
  let X := univ.filter fun x ↦ 0 < (T j).degree x
  have hx : X.card ≤ 2 * b^2 := by
    calc
      _ = ∑ _x ∈ X, 1 := by simp
      _ ≤ ∑ x ∈ X, (T j).degree x := sum_le_sum fun x h ↦ (mem_filter.mp h).2
      _ ≤ ∑ x, (T j).degree x := sum_le_sum_of_subset (subset_univ _)
      _ = 2 * (T j).edgeFinset.card := (T j).sum_degrees_eq_twice_card_edges
      _ ≤ _ := Nat.mul_le_mul_left _ ((card_le_card (edgeFinset_mono (ht j))).trans (l.upper j))
  refine le_trans (card_le_card (t := X ×ˢ (univ : Finset (Fin k))) ?_) ?_
  · intro i hi
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_controls.mp (mem_filter.mp hi).2).1⟩,
      mem_univ _⟩
  · simpa only [card_product, card_univ, Fintype.card_fin] using Nat.mul_le_mul_right k hx

theorem Lists.controls_size (l : Lists M L b α) (ht : ∀ j, T j ≤ L j) (x : V) (i : ℕ) :
    (controls L T x i).card ≤ b^2 := by
  calc
    _ = ∑ _j ∈ controls L T x i, 1 := by simp
    _ ≤ ∑ j ∈ controls L T x i, (L j).degree x := sum_le_sum fun j hj ↦
      (mem_controls.mp hj).1.trans_le (degree_le_of_le (ht j))
    _ ≤ ∑ j, (L j).degree x := sum_le_sum_of_subset (subset_univ _)
    _ ≤ _ := l.total x

theorem ListReserve.rank_data (r : ListReserve M L A T U α κ) (l : Lists M L b α)
    (ha : 0 < α) (ha' : α < 1) (hm : 0 < μ) (hl : 2 * μ ≤ (log b)^200)
    (hb : (b : ℝ)^2 ≤ exp h) (hk : 2 * (b : ℝ)^2 * k ≤ exp h) :
    RankData M A (fun j ↦ μ / (A j).edgeFinset.card)
      (fun i : V × Fin k ↦ controls L T i.1 i.2.val) (fun i ↦ 2^i.2.val) h μ := by
  have hc : 0 < 1 - α / 3 := by linarith
  have hL (j) : 2 * μ ≤ ((L j).edgeFinset.card : ℝ) := hl.trans (l.lower j)
  have hA (j) : μ ≤ ((A j).edgeFinset.card : ℝ) := by
    apply le_trans _ (r.retained j)
    exact le_trans (le_of_eq (by ring : μ = 1 / 2 * (2 * μ)))
      (mul_le_mul (by linarith) (hL j) (by positivity) hc.le)
  have hz (j) := hm.trans_le (hA j)
  refine ⟨l.matching, fun i j hij ↦ (l.separate hij).mono (edgeSet_mono (r.primary i))
      (edgeSet_mono (r.primary j)), fun j x y he ↦ l.ends j x y (r.primary j he),
      fun j x ↦ (degree_le_of_le (r.primary j)).trans (l.atMostTwo j x),
      fun j ↦ ⟨div_nonneg hm.le (hz j).le, (div_le_one (hz j)).mpr (hA j)⟩,
      fun j ↦ div_mul_cancel₀ _ (hz j).ne', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hu : (1 - α / 3) * load A x ≤ load L x := by
      unfold load
      rw [mul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      have ho : (0 : ℝ) < (L i).edgeFinset.card := (by positivity : 0 < 2 * μ).trans_le (hL i)
      rw [← mul_div_assoc, div_le_div_iff₀ (hz i) ho]
      have hd : ((A i).degree x : ℝ) ≤ (L i).degree x := by
        exact_mod_cast degree_le_of_le (v := x) (r.primary i)
      rw [mul_comm (1 - α / 3), mul_assoc]
      exact mul_le_mul hd (r.retained i) (by positivity) (by positivity)
    have hload : load A x ≤ 1 := by
      apply le_of_mul_le_mul_left _ hc
      linarith only [hu, l.budget x, ha]
    refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right hm.le hload)
    rw [load, mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  · rintro ⟨x, i⟩ ⟨j, hj⟩
    have hh : ((L j).edgeFinset.card : ℝ) < 2 * 2^i.val := by
      exact_mod_cast (mem_controls.mp hj).2.2
    exact le_of_mul_le_mul_left ((hL j).trans hh.le) (by norm_num : (0 : ℝ) < 2)
  · intro i
    exact (l.controls_card ha r.spare _ _).trans (mul_le_mul_of_nonneg_right
      (by norm_num : (2 : ℝ) ≤ 10) (by positivity))
  · intro j
    have hd := (card_le_card (edgeFinset_mono (r.primary j))).trans (l.upper j)
    exact le_trans (by exact_mod_cast hd) hb
  · intro x
    have hd : ∑ j, (A j).degree x ≤ b^2 :=
      (sum_le_sum fun j _ ↦ degree_le_of_le (r.primary j)).trans (l.total x)
    exact le_trans (by exact_mod_cast hd) hb
  · exact fun j ↦ le_trans (by exact_mod_cast l.controls_occurs r.spare j k) hk
  · exact fun i ↦ le_trans (by exact_mod_cast l.controls_size r.spare i.1 i.2.val) hb

end LinearArboricity.Cycles
