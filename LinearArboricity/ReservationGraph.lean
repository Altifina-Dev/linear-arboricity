import LinearArboricity.Host
import LinearArboricity.CompressionBound

/-! Splitting a matching and trimming lists in the reservation argument of §4.
Each supported vertex reads the bit of its unique incident matching edge.
Unsupported vertices read a diagonal pair, which cannot be an edge. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Cycles

universe u w

variable {V : Type u} [Fintype V] {W : Type w} [Fintype W]
  {M G : SimpleGraph W} {x y : W}

noncomputable def key (M : SimpleGraph W) (x : W) : Sym2 W :=
  if h : x ∈ M.support then s(x, Classical.choose h) else s(x, x)

lemma key_mem (M : SimpleGraph W) (x : W) : x ∈ key M x := by
  unfold key
  split <;> exact Sym2.mem_mk_left _ _

lemma fiber_size (M : SimpleGraph W) (e : Sym2 W) :
    (univ.filter fun x => key M x = e).card ≤ 2 := by
  refine le_trans (card_le_card (t := e.toFinset) ?_) ?_
  · intro x hx
    rw [Sym2.mem_toFinset, ← (mem_filter.mp hx).2]
    exact key_mem _ _
  · rw [Sym2.card_toFinset]
    split <;> omega

lemma key_of_adj (hm : ∀ x, M.degree x ≤ 1) (h : M.Adj x y) : key M x = s(x, y) := by
  have hx : x ∈ M.support := ⟨y, h⟩
  rw [key, dif_pos hx]
  have h1 := (M.mem_neighborFinset x (Classical.choose hx)).mpr (Classical.choose_spec hx)
  have h2 := (M.mem_neighborFinset x y).mpr h
  rw [card_le_one.mp (hm x) _ h1 _ h2]

lemma key_agree (hm : ∀ x, M.degree x ≤ 1) (h : M.Adj x y) : key M x = key M y := by
  rw [key_of_adj hm h, key_of_adj hm h.symm, Sym2.eq_swap]

def keep (G : SimpleGraph W) (P : W → Prop) : SimpleGraph W where
  Adj x y := G.Adj x y ∧ P x ∧ P y
  symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless _ h := h.1.ne rfl

omit [Fintype W] in
lemma keep_le (G : SimpleGraph W) (P : W → Prop) : keep G P ≤ G := fun _ _ h => h.1

lemma support_keep (hm : ∀ x, M.degree x ≤ 1) (z : Sym2 W → Bool) (x : W) :
    x ∈ (keep M fun v => z (key M v) = true).support ↔ x ∈ M.support ∧ z (key M x) = true := by
  constructor
  · rintro ⟨y, h⟩
    exact ⟨⟨y, h.1⟩, h.2.1⟩
  · rintro ⟨⟨y, hy⟩, hx⟩
    exact ⟨y, hy, hx, by exact (congrArg z (key_agree hm hy)).symm.trans hx⟩

lemma matching_split (hm : ∀ x, M.degree x ≤ 1) (z : Sym2 W → Bool) :
    M = (keep M fun v => z (key M v) = true) ⊔ (keep M fun v => z (key M v) = false) := by
  ext x y
  rw [sup_adj]
  constructor
  · intro h
    cases hx : z (key M x) with
    | true => exact Or.inl ⟨h, hx, by exact (congrArg z (key_agree hm h)).symm.trans hx⟩
    | false => exact Or.inr ⟨h, hx, by exact (congrArg z (key_agree hm h)).symm.trans hx⟩
  · exact fun h => h.elim And.left And.left

lemma matching_disjoint (M : SimpleGraph W) (z : Sym2 W → Bool) :
    Disjoint (keep M fun v => z (key M v) = true).support
      (keep M fun v => z (key M v) = false).support := by
  apply Set.disjoint_left.mpr
  rintro x ⟨_, hx⟩ ⟨_, hy⟩
  exact Bool.noConfusion (hx.2.1.symm.trans hy.2.1)

/-- A deleted edge is charged to an endpoint whose bit is set. The charge
is allowed to count edges with two such endpoints twice. -/
lemma keep_count (G : SimpleGraph W) (z : W → Bool) :
    G.edgeFinset.card ≤ (keep G fun v => z v = false).edgeFinset.card +
      ∑ v, if z v then G.degree v else 0 := by
  let T := keep G fun v => z v = false
  let X := univ.filter fun v => z v = true
  let Y := univ.filter fun v => ¬ z v = true
  have he (v : W) (hv : v ∈ Y) : G.degree v = degIn G X v + T.degree v := by
    have hz : z v = false := Bool.eq_false_iff.mpr (mem_filter.mp hv).2
    have he' : G.neighborFinset v \ X = T.neighborFinset v := by
      ext w
      simp [T, keep, X, hz]
    rw [← degIn_add_out G X v, he', card_neighborFinset_eq_degree]
  have h1 : (∑ v ∈ X, G.degree v) + (∑ v ∈ Y, G.degree v) = 2 * G.edgeFinset.card :=
    (sum_filter_add_sum_filter_not _ _ _).trans G.sum_degrees_eq_twice_card_edges
  have h2 : (∑ v ∈ Y, G.degree v) = (∑ v ∈ X, degIn G Y v) + ∑ v ∈ Y, T.degree v := by
    rw [← degIn_exchange, ← sum_add_distrib]
    exact sum_congr rfl he
  have h3 : (∑ v ∈ X, degIn G Y v) ≤ ∑ v ∈ X, G.degree v :=
    sum_le_sum fun _ _ => card_le_card inter_subset_left
  have h4 : (∑ v ∈ Y, T.degree v) ≤ 2 * T.edgeFinset.card :=
    (sum_le_sum_of_subset (subset_univ Y)).trans T.sum_degrees_eq_twice_card_edges.le
  rw [← sum_filter]
  change G.edgeFinset.card ≤ T.edgeFinset.card + ∑ v ∈ X, G.degree v
  omega

end LinearArboricity.Cycles
