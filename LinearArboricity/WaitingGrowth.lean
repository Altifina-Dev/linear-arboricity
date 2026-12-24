import LinearArboricity.WaitingLog

/-! Growth of the sum of logarithms over directed edges. A direct
argument avoids any choice of disjoint contraction trees. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.Directions
open Body

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {s n L : ℕ}
    {x y : V} {S : Finset V}

noncomputable def potential (G H : SimpleGraph V) (S : Finset V) (n : ℕ) :=
  ∑ y ∈ verts H, ∑ z ∈ H.neighborFinset y, log (labels G S n y z).card

noncomputable def volume (H : SimpleGraph V) := ∑ y ∈ verts H, (H.degree y : ℝ)
noncomputable def excess (H : SimpleGraph V) := volume H - 2 * (verts H).card

lemma swap (H : SimpleGraph V) (f : V → V → ℝ) :
    ∑ y ∈ verts H, ∑ x ∈ H.neighborFinset y, f x y =
      ∑ x ∈ verts H, ∑ y ∈ H.neighborFinset x, f x y := by
  have he (y) : H.neighborFinset y = (verts H).filter (fun x => H.Adj y x) := by
    ext x
    rw [mem_neighborFinset,mem_filter,mem_verts]
    exact ⟨fun h => ⟨⟨y,h.symm⟩,h⟩, fun h => h.2⟩
  simp_rw [he,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [SimpleGraph.adj_comm]

lemma Core.step (h : Core H) (hsub : H ≤ G) (hg : Girth G L)
    (hd : Near G H S s) (hn : 2*s ≤ n) (hl : 2*n+2 ≤ L)
    {y : V} (hy : y ∈ verts H) :
    (∑ z ∈ H.neighborFinset y, log (labels G S n y z).card) +
      ((H.degree y : ℝ) - 2)/2 ≤
      ∑ x ∈ H.neighborFinset y, log (labels G S (n+1) x y).card := by
  obtain ⟨x,hx⟩ := mem_verts.mp hy
  have hh : 2 ≤ H.degree y := h x y hx.symm
  have hp : (2 : ℝ) ≤ (H.neighborFinset y).card := by exact_mod_cast hh
  refine average (H.neighborFinset y) (fun z => log (labels G S n y z).card)
    (fun x => log (labels G S (n+1) x y).card) hp ?_
  intro x hx
  let T := (H.neighborFinset y).erase x
  have ht : (T.card : ℝ) = (H.neighborFinset y).card - (1 : ℝ) := by
    unfold T
    rw [card_erase_of_mem hx, Nat.cast_sub (card_pos.mpr ⟨_,hx⟩), Nat.cast_one]
  have hpos : 0 < (T.card : ℝ) := by linarith only [ht,hp]
  have hv : H.Adj y x := (mem_neighborFinset _ _ _).mp hx
  have hu (z) (hz : z ∈ T) : H.Adj y z :=
    (mem_neighborFinset _ _ _).mp (mem_erase.mp hz).2
  have hs : (T.biUnion (labels G S n y)) ⊆ labels G S (n+1) x y := by
    intro w hw
    obtain ⟨z,hz,hw⟩ := mem_biUnion.mp hw
    exact hg.forward (by omega) (hsub hv) (hsub (hu _ hz)) (mem_erase.mp hz).1.symm hw
  have ha : (T : Set V).PairwiseDisjoint (labels G S n y) := by
    intro z hz z' hz' hne
    exact hg.disjoint hl (hsub (hu _ hz)) (hsub (hu _ hz')) hne
  have hsum : ∑ z ∈ T, ((labels G S n y z).card : ℝ) ≤
      (labels G S (n+1) x y).card := by
    rw [← Nat.cast_sum, ← card_biUnion ha]
    exact Nat.cast_le.mpr (card_le_card hs)
  have he := log_sum T (fun z => (labels G S n y z).card) _ hpos
    (fun z hz => Nat.cast_pos.mpr (card_pos.mpr
      (h.nonempty hsub hg (by omega) hd (hu _ hz) hn)))
    (Nat.cast_pos.mpr (card_pos.mpr (h.nonempty hsub hg (by omega) hd hv.symm
      (by omega)))) hsum
  rw [ht] at he
  exact he

lemma Core.growth (h : Core H) (hsub : H ≤ G) (hg : Girth G L)
    (hd : Near G H S s) (hn : 2*s ≤ n) (hl : 2*n+2 ≤ L) :
    potential G H S n + excess H / 2 ≤ potential G H S (n+1) := by
  have hh := sum_le_sum (s := verts H) (fun _ hy => h.step hsub hg hd hn hl hy)
  rw [sum_add_distrib, ← Body.sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul,
    swap H (fun x y => log (labels G S (n+1) x y).card), mul_comm _ (2 : ℝ)] at hh
  exact hh

end LinearArboricity.Terminal.Directions
