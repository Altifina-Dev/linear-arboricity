import LinearArboricity.WaitingCosts
import LinearArboricity.WaitingGraphs
import LinearArboricity.Pool

/-! States (S1) and (S2) at the beginning of each stage. The accounting
allows a family of disjoint payments and joins in one step. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Waiting
open Body

universe u

attribute [local instance 2500] Body.adjDec

variable {V : Type u} [Fintype V] {d r k : ℕ} {ks : List ℕ}
    {J U D : SimpleGraph V} {Q : Fin ks.length → SimpleGraph V}
    {m : Fin ks.length → V → ℕ} {b : V → ℕ} {i : Fin ks.length}

structure Balanced (J : SimpleGraph V) (d k : ℕ) (b : V → ℕ) : Prop where
  close : ∀ v, |(b v : ℝ) - 2 * k * share d J v| ≤ 8
  sides : ∀ X Y : Finset V, Sides J X → X ∪ Y = verts J → Disjoint X Y →
    ∑ v ∈ X, b v = ∑ v ∈ Y, b v

structure Tagged (J : SimpleGraph V) (d r : ℕ) (ks : List ℕ)
    (m : Fin ks.length → V → ℕ) (b : V → ℕ) : Prop where
  stages : ∀ i, Balanced J d (ks.get i) (m i)
  rest : Balanced J d r b
  cover : ∀ v, J.degree v = b v + ∑ j, m j v

def pending (ks : List ℕ) (n : ℕ) := univ.filter (fun j : Fin ks.length => n ≤ j.val)

structure State (J : SimpleGraph V) (Q : Fin ks.length → SimpleGraph V)
    (m : Fin ks.length → V → ℕ) (b : V → ℕ) (n : ℕ) (U : SimpleGraph V) : Prop where
  sub : U ≤ J
  pools : ∀ j ∈ pending ks n, Q j ≤ U
  count : ∀ v, U.degree v = b v + ∑ j ∈ pending ks n, m j v

lemma Balanced.of_edges {D : SimpleGraph V} (hs : D ≤ J)
    (hc : ∀ v, |(D.degree v : ℝ) - 2 * k * share d J v| ≤ 8) :
    Balanced J d k (fun v => D.degree v) :=
  ⟨hc, fun _ _ h hu hd => sides_eq h hu hd hs⟩

lemma Tagged.of_edges {F : Option (Fin ks.length) → SimpleGraph V}
    (hp : joined F univ = J) (ha : Apart F univ)
    (hc : ∀ i v, |((F (some i)).degree v : ℝ) - 2 * ks.get i * share d J v| ≤ 8)
    (hr : ∀ v, |((F none).degree v : ℝ) - 2 * r * share d J v| ≤ 8) :
    Tagged J d r ks (fun i v => (F (some i)).degree v) (fun v => (F none).degree v) := by
  have hs (i) : F i ≤ J := hp ▸ (fun _ _ h => ⟨i, mem_univ _, h⟩ : F i ≤ joined F univ)
  refine ⟨fun i => Balanced.of_edges (hs _) (hc i), Balanced.of_edges (hs _) hr, ?_⟩
  intro v
  rw [← hp, ha.degree, Fintype.sum_option]

lemma Tagged.initial (h : Tagged J d r ks m b) (hq : ∀ j, Q j ≤ J) :
    State J Q m b 0 J := by
  refine ⟨le_rfl, fun j _ => hq j, fun v => ?_⟩
  simpa [pending] using h.cover v

lemma State.done (h : State J Q m b ks.length U) (v : V) : U.degree v = b v := by
  have he : pending ks ks.length = ∅ := by
    ext j
    simp [pending, j.isLt]
  rw [h.count, he, sum_empty, add_zero]

lemma pending_eq (i : Fin ks.length) : pending ks i.val = waiting i := rfl

lemma pending_step (i : Fin ks.length) :
    pending ks i.val = insert i (pending ks (i.val+1)) := by
  ext j
  simp only [pending, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

lemma State.consume (h : State J Q m b i.val U) (hd : D ≤ U)
    (safe : ∀ j ∈ pending ks (i.val+1), ∀ x y, (Q j).Adj x y → ¬ D.Adj x y)
    (hc : ∀ v, D.degree v = m i v) :
    State J Q m b (i.val+1) (U \ D) := by
  refine ⟨fun _ _ e => h.sub e.1, ?_, ?_⟩
  · intro j hj x y he
    have hh : j ∈ pending ks i.val := by rw [pending_step]; exact mem_insert_of_mem hj
    exact ⟨h.pools j hh he, safe j hj x y he⟩
  · intro v
    have he := removed hd v
    rw [hc, h.count, pending_step, sum_insert (by simp [pending])] at he
    omega

def free (U : SimpleGraph V) (Q : Fin ks.length → SimpleGraph V) (i : Fin ks.length) :=
  U \ joined Q (waiting i)

lemma State.free_degree (h : State J Q m b i.val U) (ha : Apart Q (waiting i)) (v : V) :
    (free U Q i).degree v + ∑ j ∈ waiting i, (Q j).degree v = U.degree v :=
  remove_many h.pools ha v

lemma State.step (h : State J Q m b i.val U) (ha : Apart Q (waiting i))
    {I : Type*} {S : Finset I} {F : I → SimpleGraph V} (hf : Apart F S)
    (hs : ∀ j ∈ S, F j ≤ free U Q i ⊔ Q i)
    (hc : ∀ v, ∑ j ∈ S, (F j).degree v = m i v) :
    State J Q m b (i.val+1) (U \ joined F S) := by
  have hi : i ∈ waiting i := by simp [waiting]
  have hl := joined_le hs
  refine h.consume (hl.trans (sup_le (fun _ _ e => e.1) (h.pools i hi))) ?_
    (fun v => (hf.degree v).trans (hc v))
  intro j hj x y e he
  have hn := (mem_filter.mp hj).2
  have hj' : j ∈ waiting i := mem_filter.mpr ⟨mem_univ _, show i.val ≤ j.val by omega⟩
  rcases hl he with h' | h'
  · exact h'.2 ⟨j, hj', e⟩
  · have := ha i hi j hj' x y h' e
    omega

end LinearArboricity.Waiting
