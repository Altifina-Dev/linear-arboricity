import LinearArboricity.ExtensionChoice

/-! Choice of the path-end multiplicities in v44 §5, lines 1332–1336. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense

universe u

variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {q d : ℕ} {η : ℝ}
  {F : Fin q → SimpleGraph V} {U : Finset V}

lemma degree_outside (G : SimpleGraph V) {x : V} (hx : x ∈ U) :
    (outsideClusters G {U}).degree x = (G.neighborFinset x \ U).card := by
  refine congrArg Finset.card ?_
  ext y
  simp [outsideClusters, hx]

lemma degree_sum_eq_cutSize (hH : H ≤ outsideClusters G {U}) :
    ∑ x ∈ U, H.degree x = cutSize H U := by
  refine sum_congr rfl fun x hx => congrArg Finset.card ?_
  ext y
  simp only [mem_sdiff, SimpleGraph.mem_neighborFinset]
  exact ⟨fun h => ⟨h, (hH h).2 _ (mem_singleton_self _) hx⟩, And.left⟩

lemma outside_cutSize (G : SimpleGraph V) (U : Finset V) :
    cutSize (outsideClusters G {U}) U = cutSize G U := by
  rw [← degree_sum_eq_cutSize (le_refl (outsideClusters G {U}))]
  exact sum_congr rfl fun x hx => degree_outside G hx

lemma parity_sum {α : Type*} (s : Finset α) {a b : α → ℕ}
    (h : ∀ i ∈ s, a i % 2 = b i % 2) :
    (∑ i ∈ s, a i) % 2 = (∑ i ∈ s, b i) % 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, Nat.add_mod, Nat.add_mod (b i),
      h i (mem_insert_self _ _), ih (fun j hj => h j (mem_insert_of_mem hj))]

lemma cut_parity (hG : ClusterRequirements G U d η) (hq : 2 * q = d + 1) :
    cutSize G U % 2 = U.card % 2 := by
  have he : 2 * (G.induce (U : Set V)).edgeFinset.card + cutSize G U = U.card * d := by
    rw [← sum_degIn_eq_twice_edges, cutSize, ← sum_add_distrib]
    calc
      _ = ∑ _ ∈ U, d := sum_congr rfl fun x hx => (degIn_add_out G U x).trans (hG.2 x hx).1
      _ = _ := by simp
  have hd : d % 2 = 1 := by omega
  have := congrArg (· % 2) he
  dsimp only at this
  rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod U.card, hd] at this
  simpa using this

structure Quotas (F : Fin q → SimpleGraph V) (U : Finset V) (r : Fin q → ℕ) : Prop where
  total : ∑ i, r i = U.card
  positive : ∀ i, 0 < r i
  small : ∀ i, r i ≤ 4
  parity : ∀ i, r i % 2 = cutSize (F i) U % 2

lemma size_le (hG : ClusterRequirements G U d η) (hq : 2 * q = d + 1)
    (heta : η < 1 / 10) : U.card ≤ 3 * q := by
  have hq' : 2 * (q : ℝ) = d + 1 := by exact_mod_cast hq
  have hn : (U.card : ℝ) ≤ 3 * q := by
    linarith [hG.1, mul_le_mul_of_nonneg_right heta.le (Nat.cast_nonneg d)]
  exact_mod_cast hn

lemma size_ge (hc : CutRequirements F U d η) (hq : 2 * q = d + 1) : q ≤ U.card := by
  have hodd : oddCount F U ≤ q := by
    unfold oddCount
    exact (card_filter_le _ _).trans (by simp)
  have := hc.2
  omega

theorem quotas_exist (hG : ClusterRequirements G U d η)
    (hF : Partitions (outsideClusters G {U}) F) (hc : CutRequirements F U d η)
    (hq : 2 * q = d + 1) (heta : η < 1 / 10) :
    ∃ r, Quotas F U r := by
  let a := fun i => if Odd (cutSize (F i) U) then 1 else 2
  have ha (i : Fin q) : a i % 2 = cutSize (F i) U % 2 := by
    unfold a
    split
    · exact (Nat.odd_iff.mp ‹_›).symm
    · exact (Nat.not_odd_iff.mp ‹_›).symm
  have htotal : ∑ i, a i + oddCount F U = 2 * q := by
    have hboole : ∑ i, (if Odd (cutSize (F i) U) then 1 else 0 : ℕ) = oddCount F U := by
      simp [oddCount]
    rw [← hboole, ← sum_add_distrib]
    calc
      _ = ∑ _ : Fin q, 2 := by
        refine sum_congr rfl fun i _ => ?_
        unfold a
        split <;> decide
      _ = _ := by simp [Nat.mul_comm]
  have hsum : (∑ i, a i) % 2 = U.card % 2 := by
    rw [parity_sum univ (a := a) (b := fun i => cutSize (F i) U) (fun i _ => ha i),
      ← hF.cutSize_eq_sum, outside_cutSize]
    exact cut_parity hG hq
  have hempty : oddCount F U ≤ q := by
    unfold oddCount
    exact (card_filter_le _ _).trans (by simp)
  have hc' := hc.2
  have hu := size_le hG hq heta
  let m := (U.card - ∑ i, a i) / 2
  have hm : m ≤ (univ : Finset (Fin q)).card := by
    simp only [card_univ, Fintype.card_fin]
    unfold m
    omega
  obtain ⟨S, _, hS⟩ := exists_subset_card_eq hm
  let r := fun i => a i + if i ∈ S then 2 else 0
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · have hs : ∑ i, (if i ∈ S then 2 else 0 : ℕ) = S.card * 2 := by
      rw [← sum_filter]
      simp
    unfold r
    rw [sum_add_distrib, hs, hS]
    unfold m
    omega
  · intro i
    unfold r a
    split_ifs <;> decide
  · intro i
    unfold r a
    split_ifs <;> decide
  · intro i
    unfold r
    specialize ha i
    split <;> omega

end LinearArboricity.Dense
