import LinearArboricity.DenseShort

/-! Subdivision of a path edge by an unused vertex. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense

universe u

variable {V : Type u} [Fintype V] {H P : SimpleGraph V} {x y z : V}

private lemma no_incidence (h : P.degree z = 0) {v : V} : ¬ P.Adj z v := by
  intro hv
  exact Nat.ne_of_gt ((P.degree_pos_iff_exists_adj z).mpr ⟨v, hv⟩) h

private lemma separate (hz : P.degree z = 0) (hy : y ≠ z) (hn : ¬ P.Reachable x y) :
    ¬ (addEdge P x z).Reachable y z := by
  intro hr
  have hreach (v : V) (hv : (addEdge P x z).Reachable z v) : v = z ∨ P.Reachable x v := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at hv
    induction hv with
    | refl => exact .inl rfl
    | @tail a b _ hab ih =>
      rcases (addEdge_adj P x z a b).mp hab with h | ⟨h, _⟩
      · rcases ih with rfl | ha
        · exact False.elim (no_incidence hz h)
        · exact .inr (ha.trans h.reachable)
      · rcases h with ⟨_, hb⟩ | ⟨_, rfl⟩
        · exact .inl hb
        · exact .inr .rfl
  exact hn ((hreach y hr.symm).resolve_left hy)

omit [Fintype V] in
lemma add_edge_le (h : P ≤ H) (ha : H.Adj x z) : addEdge P x z ≤ H := by
  intro a b hab
  rcases (addEdge_adj _ _ _ _ _).mp hab with hp | ⟨he, _⟩
  · exact h hp
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ha
  · exact ha.symm

lemma subdivide (hp : IsLinearForest P) (hxy : P.Adj x y) (hz : P.degree z = 0)
    (hxz : H.Adj x z) (hyz : H.Adj y z) (hle : eraseEdge P x y ≤ H) :
    ∃ Q : SimpleGraph V, IsLinearForest Q ∧ Q ≤ H ∧
      ∀ v, Q.degree v = if v = z then 2 else P.degree v := by
  let R := eraseEdge P x y
  let J := addEdge R x z
  let Q := addEdge J y z
  have hR : R ≤ P := eraseEdge_le _ _ _
  have hrz : R.degree z = 0 :=
    Nat.eq_zero_of_le_zero ((SimpleGraph.degree_le_of_le hR).trans_eq hz)
  have hrxz : ¬ R.Adj x z := fun h => no_incidence hrz h.symm
  have hrxy : ¬ R.Reachable x y := (SimpleGraph.isBridge_iff.mp
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hp.1 hxy)).2
  have hj : J.IsAcyclic := by
    apply acyclic_addEdge (hp.1.anti hR)
    intro h
    exact (Nat.ne_of_gt (linked_pos (H := R) (x := z) (y := x)
      ⟨hxz.ne, h.symm⟩)) hrz
  have hjyz : ¬ J.Reachable y z := separate hrz hyz.ne hrxy
  have hq : Q.IsAcyclic := acyclic_addEdge hj hjyz
  have hd (v : V) : Q.degree v = if v = z then 2 else P.degree v := by
    have hg : P.degree v = R.degree v + increment x y v := by
      have := degree_increment hxy.ne (eraseEdge_missing P x y) v
      rwa [add_eraseEdge hxy] at this
    unfold Q
    rw [degree_increment hyz.ne (fun h => hjyz h.reachable)]
    unfold J
    rw [degree_increment hxz.ne hrxz, hg]
    by_cases hv : v = z
    · subst v
      simp [increment, hrz]
    · have hne := hxy.ne
      simp only [increment, hv, or_false, if_false]
      split_ifs <;> first | omega | grind
  refine ⟨Q, ⟨hq, fun v => ?_⟩, add_edge_le (add_edge_le hle hxz) hyz, hd⟩
  rw [hd]
  split
  · exact le_rfl
  · exact hp.2 v

end LinearArboricity.Dense
