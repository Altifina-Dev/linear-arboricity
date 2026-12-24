import LinearArboricity.FullProbVisit

/-! Count the distinct supports of walks of all lengths up to a given
bound, so the singleton set needs no special padding. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.FullProb

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V} {r s : ℕ}

noncomputable def supports (G : SimpleGraph V) : ℕ → V → Finset (Finset V)
  | 0, v => {{v}}
  | n+1, v => insert {v} ((G.neighborFinset v).biUnion fun w =>
      (supports G n w).image (insert v))

lemma walk_support (n : ℕ) {w : V} (p : G.Walk v w) (h : p.length ≤ n) :
    p.support.toFinset ∈ supports G n v := by
  induction n generalizing v with
  | zero =>
    cases p with
    | nil => simp [supports]
    | cons => simp at h
  | succ n ih =>
    cases p with
    | nil => simp [supports]
    | @cons v u _ ha p =>
      rw [Walk.support_cons,List.toFinset_cons,supports]
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨u,(mem_neighborFinset _ _ _).mpr ha,
        mem_image_of_mem _ (ih _ (by simpa using h))⟩)

lemma supports_size (hr : 2 ≤ r) (hd : ∀ x, G.degree x ≤ r) (n : ℕ) (v : V) :
    (supports G n v).card + 1 ≤ r^(n+1) := by
  induction n generalizing v with
  | zero => simpa [supports] using hr
  | succ n ih =>
    let T := G.neighborFinset v
    let B (w) := (supports G n w).image (insert v)
    have hh : (T.biUnion B).card ≤ r * (r^(n+1)-1) := by
      calc
        _ ≤ ∑ w ∈ T, (B w).card := card_biUnion_le
        _ ≤ ∑ _w ∈ T, (r^(n+1)-1) := sum_le_sum fun w _ =>
          card_image_le.trans (by have := ih w; omega)
        _ = T.card * (r^(n+1)-1) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (hd v)
    rw [supports]
    refine le_trans (Nat.add_le_add_right (card_insert_le _ _) _) ?_
    have hp : 1 ≤ r^(n+1) := Nat.one_le_of_lt (pow_pos (show 0 < r by omega) _)
    change (T.biUnion B).card + 1 + 1 ≤ _
    rw [pow_succ' r (n+1),← Nat.sub_add_cancel hp, Nat.mul_add, mul_one]
    omega

/-- Lemma 3.6(3). Distinct sets are counted once regardless of how
many walks run through them. -/
theorem connected_sets (hr : 2 ≤ r) (hs : 0 < s) (hd : ∀ x, G.degree x ≤ r) (v : V) :
    (univ.filter fun U : Finset V =>
      v ∈ U ∧ U.card ≤ s ∧ (G.induce (U : Set V)).Connected).card ≤ r^(2*s) := by
  have hh := supports_size hr hd (2*s-1) v
  rw [Nat.sub_add_cancel (by omega)] at hh
  refine le_trans (card_le_card ?_) ((Nat.le_succ _).trans hh)
  intro U hu
  obtain ⟨hv,hn,hc⟩ := (mem_filter.mp hu).2
  obtain ⟨p,hp,he⟩ := tour hc hv
  rw [← hp]
  exact walk_support _ _ (by omega)

end LinearArboricity.FullProb
