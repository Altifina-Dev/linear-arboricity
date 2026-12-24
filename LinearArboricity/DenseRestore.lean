import LinearArboricity.DenseShort

/-! Restore the reserved two-edge path and track the support bounds. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Short

universe u

variable {V : Type u} [Fintype V] {H : SimpleGraph V} {q : ℕ} {U : Finset V}
  {T I : Fin q → Finset V} {p : Fin q → V → V} {γ : ℝ} {x y z : V} {c : Fin q}

variable (s : Short H U T I p c x y z)
include s

lemma restore (hr : Solved (removePath H x y z) (fewer T c x y) (more I c x y z) U p) :
    Solved H T I U p := by
  obtain ⟨F, hF, hf⟩ := hr
  have unused (v) (hv : v ∈ more I c x y z c) : (F c).degree v = 0 := by
    have hh := (hf c).1 v (s.restricted.isolates c hv)
    have hnt := disjoint_right.mp (s.restricted.disjoint c) hv
    simpa [weight, hv, hnt] using hh
  have hx := unused x (by simp [more])
  have hy := unused y (by simp [more])
  have hz := unused z (by simp [more])
  let J := insertColor F c x z
  let K := insertColor J c y z
  have hj : J c = addEdge (F c) x z := by simp [J, insertColor]
  have hk : K c = addEdge (J c) y z := by simp [K, insertColor]
  have hn : ¬ (F c).Adj x z := fun h =>
    eraseEdge_missing _ _ _ (hF.2.1 c h)
  have hJ : Partitions (eraseEdge H y z) J := by
    have h := hF.insertColor c s.xz.ne (eraseEdge_missing _ _ _) hx (by omega)
    rw [removePath, add_eraseEdge s.left_present] at h
    exact h
  have hn' : ¬ (J c).Adj y z := fun h =>
    eraseEdge_missing _ _ _ (hJ.2.1 c h)
  have hK : Partitions H K := by
    have hjy : (J c).degree y = 0 := by rw [hj, degree_addEdge_of_ne s.ne s.yz.ne, hy]
    have hjz : (J c).degree z ≤ 1 := by rw [hj, degree_addEdge_right s.xz.ne hn, hz]
    have h := hJ.insertColor c s.yz.ne (eraseEdge_missing _ _ _) hjy hjz
    rw [add_eraseEdge s.yz] at h
    exact h
  refine ⟨K, hK, fun i => ?_⟩
  by_cases hic : i = c
  · subst i
    constructor
    · intro v hv
      have hh := (hf c).1 v hv
      rw [s.weight_change] at hh
      rw [hk, degree_increment s.yz.ne hn', hj, degree_increment s.xz.ne hn]
      omega
    · intro v hv
      have hxy : (K c).Reachable x y := by
        have hxz : (K c).Adj x z := by
          rw [hk, addEdge_adj]
          left
          rw [hj, addEdge_adj]
          exact .inr ⟨.inl ⟨rfl, rfl⟩, s.xz.ne⟩
        have hyz : (K c).Adj y z := by
          rw [hk, addEdge_adj]
          exact .inr ⟨.inl ⟨rfl, rfl⟩, s.yz.ne⟩
        exact hxz.reachable.trans hyz.symm.reachable
      by_cases hvx : v = x
      · rw [hvx, s.mate]
        exact hxy
      by_cases hvy : v = y
      · rw [hvy, s.reverse]
        exact hxy.symm
      have hsub : F c ≤ K c := by
        rw [hk, hj]
        exact le_trans le_sup_left le_sup_left
      exact ((hf c).2 v (by simp [fewer, hvx, hvy, hv])).mono hsub
  · have hh : K i = F i := by simp [K, J, insertColor, hic]
    rw [hh]
    simpa [fewer, more, hic] using hf i

lemma fewer_total :
    ∑ i, (fewer T c x y i).card < ∑ i, (T i).card := by
  have ht := s.count
  refine sum_lt_sum (fun i _ => ?_) ⟨c, mem_univ _, by omega⟩
  by_cases hi : i = c
  · subst i
    omega
  · simp [fewer, hi]

lemma sparse (hs : SparseSupports U T I γ) (hl : (load T I z : ℝ) + 1 ≤ 5 * γ * U.card) :
    SparseSupports U (fewer T c x y) (more I c x y z) γ := by
  constructor
  · intro i
    by_cases hi : i = c
    · subst i
      have hsum := congrArg Finset.card s.support_eq
      rw [card_union_of_disjoint (s.restricted.disjoint c),
        card_insert_of_notMem s.fresh, card_union_of_disjoint (s.valid.disjoint c)] at hsum
      have hn : 2 * (fewer T c x y c).card + (more I c x y z c).card ≤
          2 * (T c).card + (I c).card := by have := s.count; omega
      exact le_trans (by exact_mod_cast hn) (hs.small c)
    · simpa [fewer, more, hi] using hs.small i
  · intro v hv
    have he : load (fewer T c x y) (more I c x y z) v =
        load T I v + if v = z then 1 else 0 := by
      have hsum : ∑ i ∈ univ.erase c,
          (if v ∈ fewer T c x y i ∪ more I c x y z i then 1 else 0 : ℕ) =
          ∑ i ∈ univ.erase c, (if v ∈ T i ∪ I i then 1 else 0 : ℕ) := by
        refine sum_congr rfl fun i hi => ?_
        simp [fewer, more, (mem_erase.mp hi).1]
      unfold load
      rw [← add_sum_erase univ _ (mem_univ c), ← add_sum_erase univ _ (mem_univ c),
        hsum, s.support_eq]
      by_cases h : v = z
      · subst v
        rw [if_pos (mem_insert_self _ _), if_neg s.fresh, if_pos rfl]
        omega
      · simp [h]
    rw [he]
    by_cases h : v = z
    · subst v
      simpa using hl
    · simpa [h] using hs.light v hv

end LinearArboricity.Dense.Short
