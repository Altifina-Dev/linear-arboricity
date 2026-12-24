import LinearArboricity.WaitingExcess

/-! Prune leaves, preserving or increasing the total degree excess. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.Directions
open Body

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {s d : ℕ} {S : Finset V}

lemma volume_edges (H : SimpleGraph V) :
    volume H = 2 * (H.edgeFinset.card : ℝ) := by
  have he : volume H = ∑ v, (H.degree v : ℝ) :=
    sum_subset (subset_univ _) fun v _ hv => by rw [degree_out hv, Nat.cast_zero]
  rw [he, ← Nat.cast_sum, H.sum_degrees_eq_twice_card_edges]
  simp

lemma volume_mono (hs : H ≤ G) : volume H ≤ volume G := by
  rw [volume_edges,volume_edges]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (card_le_card (edgeFinset_mono hs))) (by norm_num)

lemma peel (H : SimpleGraph V) (hn : ¬Core H) :
    ∃ K ≤ H, (verts K).card < (verts H).card ∧ excess H ≤ excess K := by
  unfold Core at hn
  push Not at hn
  obtain ⟨x,y,hxy,hy⟩ := hn
  let K := Cycles.keep H (· ≠ y)
  have hk : K ≤ H := Cycles.keep_le _ _
  have hx (z) (hz : H.Adj y z) : z = x := card_le_one.mp
    (show (H.neighborFinset y).card ≤ 1 from Nat.le_of_lt_succ hy)
    _ ((mem_neighborFinset _ _ _).mpr hz) _ ((mem_neighborFinset _ _ _).mpr hxy.symm)
  have hu : verts K ⊆ (verts H).erase y := by
    intro z hz
    obtain ⟨w,hw⟩ := mem_verts.mp hz
    exact mem_erase.mpr ⟨hw.2.1,mem_verts.mpr ⟨w,hw.1⟩⟩
  have hl := lt_of_le_of_lt (card_le_card hu) (card_erase_lt_of_mem
    (show y ∈ verts H from mem_verts.mpr ⟨x,hxy.symm⟩))
  have he : H.edgeFinset ⊆ insert s(y,x) K.edgeFinset := by
    intro e
    induction e using Sym2.inductionOn with
    | _ v w =>
      intro he
      have hh : H.Adj v w := by simpa using he
      by_cases hv : v = y
      · subst v
        rw [hx w hh]
        exact mem_insert_self _ _
      by_cases hw : w = y
      · subst w
        rw [hx v hh.symm, Sym2.eq_swap]
        exact mem_insert_self _ _
      exact mem_insert_of_mem (mem_edgeFinset.mpr (show K.Adj v w from ⟨hh,hv,hw⟩))
  have hh : (H.edgeFinset.card : ℝ) ≤ K.edgeFinset.card + 1 := by
    exact_mod_cast (card_le_card he).trans (card_insert_le _ _)
  have hv : ((verts K).card : ℝ) + 1 ≤ (verts H).card := by exact_mod_cast hl
  refine ⟨K,hk,hl,?_⟩
  rw [excess,excess,volume_edges,volume_edges]
  linarith only [hh,hv]

theorem prune (H : SimpleGraph V) :
    ∃ K ≤ H, Core K ∧ excess H ≤ excess K := by
  generalize he : (verts H).card = n
  induction n using Nat.strong_induction_on generalizing H with
  | h n ih =>
    by_cases h : Core H
    · exact ⟨H,le_rfl,h,le_rfl⟩
    obtain ⟨K,hk,hl,ht⟩ := peel H h
    obtain ⟨J,hj,hc,hu⟩ := ih _ (hl.trans_eq he) K rfl
    exact ⟨J,hj.trans hk,hc,ht.trans hu⟩

theorem sparse (hsub : H ≤ G)
    (hg : ∀ x, ∀ p : G.Walk x x, p.IsCycle → 100 * s * log d < p.length)
    (hd : Near G H S s) (hs : S.card ≤ d^3)
    (hs' : 1 ≤ s) (hd' : 1 ≤ log d) {R : ℝ} (hr : 0 ≤ R)
    (hu : volume H ≤ 2 * s * R) (he : R - 2*S.card ≤ excess H) :
    R ≤ 4*S.card := by
  obtain ⟨K,hk,hc,ht⟩ := prune H
  have hh : Near G K S s := by
    rintro z ⟨w,hz⟩
    exact hd z ⟨w,hk hz⟩
  exact hc.directions (hk.trans hsub) hg hh hs hs' hd' hr
    ((volume_mono hk).trans hu) (he.trans ht)

end LinearArboricity.Terminal.Directions
