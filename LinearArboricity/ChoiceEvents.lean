import LinearArboricity.ChoiceOrient
import LinearArboricity.ChoiceAreas
import LinearArboricity.ChoiceTests

/-!
# Rank tests for lists and individual ends

For an end x, require an upper bound for every possible state of a neighbor.
The retained edges at x use only one such state. In this way all the tests
are unconditional and can use the same local lemma.
-/

open scoped Classical
open Finset SimpleGraph Real

namespace LinearArboricity.Cycles.Ranks

open Sampling LocalLemma

attribute [local instance 2500] rankDec

universe u

variable {V : Type u} [Fintype V] {n r : ℕ} {M G : SimpleGraph V}

abbrev Row (V : Type u) (n r : ℕ) := Fin n ⊕ V × State r

noncomputable def area (T : Fin n → SimpleGraph V) (i : Row V n r) :=
  match i with
  | .inl j => tips (T j)
  | .inr p => around T p.1

noncomputable def read (M : SimpleGraph V) (T : Fin n → SimpleGraph V) (i : Row V n r) :=
  (area T i).image (key M)

noncomputable def count (M : SimpleGraph V) (T : Fin n → SimpleGraph V)
    (i : Row V n r) : Draw V r → ℝ :=
  match i with
  | .inl j => tests (T j).edgeFinset (take M)
  | .inr p => tests (around T p.1) (fun z y ↦ state M z y = p.2)

private theorem state_agree {z z' : Draw V r} {S : Finset V}
    (h : ∀ k ∈ S.image (key M), z k = z' k) (x : V) (hx : x ∈ S) :
    state M z x = state M z' x := by
  unfold state
  rw [h _ (mem_image_of_mem _ hx)]

theorem count_reads (M : SimpleGraph V) (T : Fin n → SimpleGraph V) (i : Row V n r) :
    Reads (count M T i) (read M T i) := by
  cases i with
  | inl j =>
    apply tests_reads
    intro z z' h e he
    have hu := state_agree (M := M) (S := tips (T j)) h
    unfold take
    rw [hu _ (tips_of_mem he (Sym2.out_fst_mem e)), hu _ (tips_of_mem he (Sym2.out_snd_mem e))]
  | inr p =>
    apply tests_reads
    intro z z' h y hy
    rw [state_agree (M := M) (S := around T p.1) h y hy]

theorem key_card (M : SimpleGraph V) (k : Sym2 V) :
    (univ.filter fun x ↦ key M x = k).card ≤ 2 := by
  refine le_trans (card_le_card (t := k.toFinset) ?_) ?_
  · intro x hx
    rw [Sym2.mem_toFinset, ← (mem_filter.mp hx).2]
    exact key_mem _ _
  · rw [Sym2.card_toFinset]
    split <;> omega

noncomputable def touches (M G : SimpleGraph V) (k : Sym2 V) :=
  (univ.filter fun x ↦ key M x = k).biUnion fun x ↦ G.incidenceFinset x

theorem touches_card (M : SimpleGraph V) (hg : ∀ x, G.degree x ≤ 2) (k : Sym2 V) :
    (touches M G k).card ≤ 4 := by
  calc
    _ ≤ ∑ x ∈ univ.filter (fun x ↦ key M x = k), (G.incidenceFinset x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ univ.filter (fun x ↦ key M x = k), 2 :=
      sum_le_sum fun x _ ↦ by rw [card_incidenceFinset_eq_degree]; exact hg x
    _ ≤ _ := by rw [sum_const, smul_eq_mul]; have := key_card M k; omega

theorem count_changes (M : SimpleGraph V) (T : Fin n → SimpleGraph V)
    (ht : ∀ j x, (T j).degree x ≤ 2) (i : Row V n r) :
    Changes (count M T i) (read M T i) (fun _ ↦ 4) := by
  cases i with
  | inl j =>
    apply tests_changes _ _ _ (touches M (T j)) 4 (touches_card M (ht j))
    intro k z z' h e he ho
    have heq (x : V) (hx : x ∈ e) : state M z x = state M z' x := by
      have hk : key M x ≠ k := by
        intro hk
        exact ho (mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hk⟩, by
          rw [incidenceFinset_eq_filter]; exact mem_filter.mpr ⟨he, hx⟩⟩)
      unfold state
      rw [h _ hk]
    unfold take
    rw [heq _ (Sym2.out_fst_mem e), heq _ (Sym2.out_snd_mem e)]
  | inr p =>
    apply tests_changes _ _ _ (fun k ↦ univ.filter fun x ↦ key M x = k)
      4 (fun k ↦ (key_card M k).trans (by decide))
    intro k z z' h y _ hy
    have hk : key M y ≠ k := fun he ↦ hy (mem_filter.mpr ⟨mem_univ _, he⟩)
    unfold state
    rw [h _ hk]

theorem label_mean (hm : ∀ x, M.degree x ≤ 1) (hr : 0 < r)
    (T : Fin n → SimpleGraph V)
    (he : ∀ j x y, (T j).Adj x y → x ∈ M.support ∧ y ∈ M.support ∧ ¬M.Adj x y)
    (j : Fin n) :
    mean (weight (fun _ : Sym2 V ↦ mass r)) (count M T (.inl j)) =
      (T j).edgeFinset.card * ((1 - 1 / r) / (2 * r)) :=
  tests_mean _ _ _ _ (take_mean hm hr (he j))

theorem end_mean (M : SimpleGraph V) (hr : 0 < r)
    (T : Fin n → SimpleGraph V) (x : V) (s : State r) :
    mean (weight (fun _ : Sym2 V ↦ mass r)) (count M T (.inr (x, s))) =
      (around T x).card * (1 / (2 * r)) := by
  apply tests_mean
  intro y _
  have he := mean_one_state hr (key M y) (orient M y r) s
  refine Eq.trans (congrArg (mean _) ?_) he
  funext z
  change (@ite ℝ (state M z y = s) (Classical.propDecidable _) 1 0) =
    (if state M z y = s then 1 else 0)
  by_cases h : state M z y = s <;> simp [h]

end LinearArboricity.Cycles.Ranks
