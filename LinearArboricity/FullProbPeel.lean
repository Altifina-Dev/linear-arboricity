import LinearArboricity.Trail

/-! The minimum-degree subgraph in Lemma 3.6(1).
Every deletion removes every incident edge, counting a loop only once. -/

open Finset
open scoped Classical

namespace LinearArboricity.FullProb

open Signs

variable {V E : Type*} {g : Ends E V} {S : Finset E} {r s : ℕ}

lemma lost (g : Ends E V) (S : Finset E) (x : V) :
    (S.filter fun e => 0 < inc g e x).card ≤ degree g S x := by
  let T := S.filter fun e => 0 < inc g e x
  have hh : T.card = ∑ _e ∈ T, (1:ℕ) := by simp
  refine hh.le.trans ((sum_le_sum (g := fun e => inc g e x)
    (fun e he => (mem_filter.mp he).2)).trans ?_)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _

lemma peel {W : Finset V} (he : ∀ e ∈ S, ∀ b, g e b ∈ W) (hm : r * W.card < S.card) :
    ∃ U ⊆ W, U.Nonempty ∧ ∃ T ⊆ S,
      (∀ e ∈ T, ∀ b, g e b ∈ U) ∧ (∀ x ∈ U, r+1 ≤ degree g T x) := by
  induction W using Finset.strongInductionOn generalizing S with
  | _ W ih =>
    obtain ⟨e,he'⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hm)
    by_cases h : ∀ x ∈ W, r+1 ≤ degree g S x
    · exact ⟨W,Subset.rfl,⟨_,he e he' false⟩,S,Subset.rfl,he,h⟩
    push_neg at h
    obtain ⟨x,hx,hx'⟩ := h
    let T := S.filter fun e => ¬0 < inc g e x
    have hu : ∀ e ∈ T, ∀ b, g e b ∈ W.erase x := by
      intro e he'' b
      obtain ⟨hh,hz⟩ := mem_filter.mp he''
      refine mem_erase.mpr ⟨?_,he e hh b⟩
      intro hb
      apply hz
      cases b <;> simp [inc,hb]
    have hn : r * (W.erase x).card < T.card := by
      have hh := lost g S x
      have hsum : (S.filter fun e => 0 < inc g e x).card + T.card = S.card :=
        filter_card_add_filter_neg_card_eq_card _
      rw [← card_erase_add_one hx,mul_add,mul_one] at hm
      omega
    obtain ⟨U,hU,hU',R,hR,hr⟩ := ih _ (erase_ssubset hx) hu hn
    exact ⟨U,hU.trans (erase_subset _ _),hU',R,hR.trans (filter_subset _ _),hr⟩

/-- Lemma 3.6(1), with edges individually indexed and two ends per edge. -/
theorem minimum_subgraph [Fintype V] (g : Ends E V) (hm : r * Fintype.card V < S.card) :
    ∃ U : Finset V, U.Nonempty ∧ ∃ T ⊆ S,
      (∀ e ∈ T, ∀ b, g e b ∈ U) ∧ (∀ x ∈ U, r+1 ≤ degree g T x) := by
  obtain ⟨U,_,hh⟩ := peel (g := g) (W := univ) (S := S) (r := r)
    (fun _ _ _ => mem_univ _) (by rwa [card_univ])
  exact ⟨U,hh⟩

end LinearArboricity.FullProb
