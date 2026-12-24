import LinearArboricity.DenseExceptional

/-! Sufficient conditions on the remaining layer edges. A solution of the
degree equations and a connection from every positive-degree vertex to an
end suffice. Acyclicity and the prescribed pairings then follow. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense

universe u

variable {V : Type u} [Fintype V] {H : SimpleGraph V} {q : ℕ} {U L : Finset V}
  {F K : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {p : Fin q → V → V}

lemma Valid.touching_eq (hv : Valid H U T I p) (L : Finset V) :
    touching H (U \ L) = outsideClusters H {L} := by
  ext x y
  constructor
  · rintro ⟨h, hx | hy⟩
    · exact ⟨h, fun A ha hxa => False.elim ((mem_sdiff.mp hx).2 (mem_singleton.mp ha ▸ hxa))⟩
    · exact ⟨h, fun A ha _ hya => (mem_sdiff.mp hy).2 (mem_singleton.mp ha ▸ hya)⟩
  · intro h
    by_cases hx : x ∈ L
    · exact ⟨h.1, .inr (mem_sdiff.mpr ⟨hv.confined h.1.symm,
        h.2 _ (mem_singleton_self _) hx⟩)⟩
    · exact ⟨h.1, .inl (mem_sdiff.mpr ⟨hv.confined h.1, hx⟩)⟩

/-- K colors the layer edges. The degree equation counts the prescribed
isolates twice and each terminal once. No color may have a nontrivial
component avoiding the terminals. -/
structure Adjusted (H : SimpleGraph V) (U L : Finset V) (T I : Fin q → Finset V)
    (F K : Fin q → SimpleGraph V) : Prop where
  inside : ∀ i, K i ≤ interior H L
  unique : ∀ x y, (interior H L).Adj x y ↔ ∃! i, (K i).Adj x y
  degrees : ∀ i, ∀ v ∈ U, (F i).degree v + (K i).degree v + weight (T i) (I i) v = 2
  connected : ∀ i, ∀ v ∈ U, 0 < (F i).degree v + (K i).degree v →
    ∃ t ∈ T i, (F i ⊔ K i).Reachable v t

def merged (F K : Fin q → SimpleGraph V) (i : Fin q) := F i ⊔ K i

theorem solve_adjusted (hv : Valid H U T I p) (hp : ∀ i, (T i).card = 2)
    (he : Exceptional H (U \ L) T I p F) (hk : Adjusted H U L T I F K) :
    Solved H T I U p := by
  have hf := he.partition
  rw [hv.touching_eq] at hf
  let J := merged F K
  have heq (i) (v) : (J i).degree v = (F i).degree v + (K i).degree v :=
    degree_glued (J := J i) rfl (hf.2.1 i) (hk.inside i) v
  have hpos (i) (v) (hd : 0 < (J i).degree v) : v ∈ U := by
    obtain ⟨w, hw⟩ := ((J i).degree_pos_iff_exists_adj v).mp hd
    change (F i).Adj v w ∨ (K i).Adj v w at hw
    exact hv.confined (hw.elim (fun h => (hf.2.1 i h).1) (fun h => (hk.inside i h).1))
  have hdeg (i) (v) (h : v ∈ U) :
      (J i).degree v + weight (T i) (I i) v = 2 := by rw [heq]; exact hk.degrees i v h
  have hone (i) (v) : (J i).degree v = 1 ↔ v ∈ T i := by
    constructor
    · intro h
      have hh := hdeg i v (hpos i v (by omega))
      by_contra ht
      simp only [weight, if_neg ht] at hh
      split at hh <;> omega
    · intro ht
      have hh := hdeg i v (hv.terms i ht)
      have hi := disjoint_left.mp (hv.disjoint i) ht
      simp [weight, ht, hi] at hh
      omega
  have hlin (i) : IsLinearForest (J i) := by
    have hu (v) : (J i).degree v ≤ 2 := by
      by_cases h : 0 < (J i).degree v
      · have := hdeg i v (hpos i v h)
        omega
      · omega
    refine ⟨?_, hu⟩
    intro v w hw
    have h2 := saturated hu hw .rfl
    have hv' := hpos i v (by omega)
    rw [heq] at h2
    obtain ⟨t, ht, hr⟩ := hk.connected i v hv' (by omega)
    have h1 := (hone i t).mpr ht
    have := saturated hu hw hr
    omega
  have hK : Partitions (interior H L) K := by
    refine ⟨fun i => ⟨(hlin i).1.anti (show K i ≤ J i from le_sup_right),
      fun v => ?_⟩, hk.inside, hk.unique⟩
    have := (hlin i).2 v
    rw [heq] at this
    omega
  refine ⟨J, glue_partitions hf hK hlin, fun i => ⟨hdeg i, ?_⟩⟩
  intro x hx
  obtain ⟨hy, hne, _⟩ := hv.pairs i x hx
  have ht : T i = {p i x, x} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset hy (singleton_subset_iff.mpr hx))
      ((hp i).trans_le (card_pair hne).ge)
  obtain ⟨z, ⟨hz, hreach, hdz⟩, _⟩ := other_endpoint (hlin i) ((hone i x).mpr hx)
  have hz' := (hone i z).mp hdz
  rw [ht, mem_insert, mem_singleton] at hz'
  rwa [hz'.resolve_right hz] at hreach

end LinearArboricity.Dense
