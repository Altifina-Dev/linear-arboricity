import LinearArboricity.FullTerminalReturn

/-! Why the exponent denoted K in the conclusion of Lemma 9.15
must be allowed to change. Join m paths of length six at their
midpoints. There are three deterministic passages of length four
through the midpoint on each path. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.FixedExponent
open LocalLemma Sampling Directions Sequence Signs Links Multi

variable {m : ℕ}

abbrev Point (m : ℕ) := Option (Fin m × Fin 7)
abbrev Edge (m : ℕ) := Fin m × Fin 6
abbrev Index (m : ℕ) := Fin m × Fin 3

def node (i : Fin m) (t : ℕ) : Point m :=
  if t = 3 then none else some (i,⟨t%7,Nat.mod_lt _ (by decide)⟩)

lemma node_eq {i j : Fin m} {t u : ℕ} (ht : t < 7) (hu : u < 7) :
    node i t = node j u ↔ t = u ∧ (t = 3 ∨ i = j) := by
  by_cases ha : t = 3 <;> by_cases hb : u = 3
  · simp [ha,hb,node]
  · simp [node,ha,hb,Ne.symm hb]
  · simp [node,ha,hb]
  · simp [node,ha,hb,Fin.ext_iff,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt hu,and_comm]

def ends (m : ℕ) : Ends (Edge m) (Point m) :=
  fun e b => node e.1 (e.2.val + if b then 1 else 0)

noncomputable local instance (priority := 2500) pointDec : DecidableEq (Point m) :=
  fun _ _ => Classical.propDecidable _

lemma degree_bound (v : Point m) : Signs.degree (ends m) univ v ≤ 2*m := by
  have hh (b : Bool) : (univ.filter fun e => ends m e b = v).card ≤ m := by
    refine le_trans (card_le_card_of_injOn Prod.fst (t := (univ : Finset (Fin m)))
      (fun _ _ => mem_univ _) ?_) (by simp)
    intro e he f hf h
    have hu := (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm
    unfold ends at hu
    have hw := (node_eq (by split <;> omega) (by split <;> omega)).mp hu
    exact Prod.ext h (Fin.ext (by omega))
  unfold Signs.degree Signs.inc
  simp only [card_filter] at hh
  rw [sum_add_distrib,two_mul]
  exact Nat.add_le_add (hh false) (hh true)

lemma forest (m : ℕ) (r : ℝ) : Above (ends m) univ r := by
  intro X _ hc
  let level (e : Edge m) := max (5-e.2.val) e.2.val
  obtain ⟨e,he,hmax⟩ := exists_max_image X level hc.nonempty
  let t := if e.2.val < 3 then e.2.val else e.2.val+1
  have ht : t < 7 := by unfold t; split <;> omega
  have hn : t ≠ 3 := by unfold t; split <;> omega
  let v := node e.1 t
  have hv : Signs.degree (ends m) X v = 1 := by
    unfold Signs.degree
    rw [sum_eq_single_of_mem e he]
    · simp only [Signs.inc,ends,v,Bool.false_eq_true,if_false,if_true,add_zero,
        node_eq (show e.2.val < 7 by omega) ht,node_eq (show e.2.val+1 < 7 by omega) ht,
        or_true,and_true]
      unfold t
      split_ifs <;> omega
    intro f hf hfe
    have hh := hmax f hf
    unfold level at hh
    have hu (j : ℕ) (hj : j ≤ 1) : node f.1 (f.2.val+j) ≠ v := by
      intro h
      obtain ⟨hs,hx⟩ := (node_eq (by omega) ht).mp h
      have hy : f.1 = e.1 := hx.resolve_left (by omega)
      exact hfe (Prod.ext hy (Fin.ext (by unfold t at hs; split at hs <;> omega)))
    simp only [Signs.inc,ends,Bool.false_eq_true,if_false,if_true,
      if_neg (show node f.1 f.2.val ≠ v from hu 0 (by decide)),if_neg (hu 1 le_rfl),add_zero]
  obtain ⟨k,hk⟩ := hc.even v
  omega

noncomputable def path (a : Index m) : Sequence (graph (ends m) univ) where
  len := 4
  atV j := node a.1 (a.2.val+j)
  adj j hj := by
    let e : Edge m := (a.1,⟨a.2.val+j,by omega⟩)
    rw [graph,fromEdgeSet_adj]
    refine ⟨mem_image.mpr ⟨e,mem_univ _,?_⟩,?_⟩
    · simp [endpoints,ends,e,add_assoc]
    · rw [Ne, node_eq (by omega) (by omega)]
      omega
  simple i j _ hi hj he := by
    have hh := (node_eq (by omega) (by omega)).mp he
    omega

end LinearArboricity.Terminal.FixedExponent
