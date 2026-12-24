import LinearArboricity.WaitingTrialPlace

/-! Any unused real positions are vacancies. Padding after the
first transfer also accounts for the two newly vacant positions
of each transferred edge. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project.Input
open Signs Splitting Links

variable {V U I : Type*} [Fintype V] [Fintype I] [Fintype U]
    {G F : SimpleGraph V} {T K : Finset V} {p : V → V → Bool}
    {Q : Finset (Option U)} {D : Input V I U}

def FitsIn (D : Input V I U) (G : SimpleGraph V) (T : Finset V) (p : V → V → Bool) :=
  ∀ a, (usedAt G T p a).card + (D.used T a).card ≤ slots T a

omit [Fintype U] in
lemma FitsIn.mono (h : D.FitsIn G T p) (hs : F ≤ G) : D.FitsIn F T p :=
  fun a => (Nat.add_le_add_right (card_le_card (used_mono hs T p a)) _).trans (h a)

omit [Fintype U] in
lemma FitsIn.fits (h : D.FitsIn G T p) : Fits G T p := by
  intro a
  refine le_trans (Nat.le_add_right _ _) ((h a).trans ?_)
  unfold slots required
  split
  · exact le_rfl
  · split <;> decide

noncomputable def vacant (D : Input V I U) (G : SimpleGraph V) (T : Finset V)
    (p : V → V → Bool) (a : V × Bool) :=
  slots T a - ((usedAt G T p a).card + (D.used T a).card)

abbrev Filled (D : Input V I U) (G : SimpleGraph V) (T : Finset V) (p : V → V → Bool) :=
  I ⊕ ((a : V × Bool) × Fin (D.vacant G T p a))

def pad (D : Input V I U) (G : SimpleGraph V) (T : Finset V) (p : V → V → Bool) :
    Input V (D.Filled G T p) U where
  place := Sum.elim D.place Sigma.fst
  node := Sum.elim D.node (fun _ => none)
  side := Sum.elim D.side (fun _ => true)

omit [Fintype U] in
lemma fixed {a : V × Bool} (k : Fin (D.vacant G T p a)) : site T a = a := by
  rcases a with ⟨v,b⟩
  by_cases hv : v ∈ T
  · simp [site,hv]
  · cases b
    · simp [site]
    · have h := k.isLt
      simp [vacant,slots,hv] at h

omit [Fintype U] in
lemma FitsIn.pad (h : D.FitsIn G T p) : (D.pad G T p).Full G T p := by
  intro a
  have hh : ((D.pad G T p).used T a).card = (D.used T a).card + D.vacant G T p a := by
    rw [used,card_filter,Fintype.sum_sum_type,Fintype.sum_sigma]
    congr 1
    · rw [used,card_filter]
      rfl
    · have ht (b : V × Bool) :
          (∑ k : Fin (D.vacant G T p b), if site T b = a then 1 else 0 : ℕ) =
            if b = a then D.vacant G T p b else 0 := by
        by_cases he : b = a
        · subst b
          rw [if_pos rfl]
          calc
            _ = ∑ _ : Fin (D.vacant G T p a), 1 :=
              sum_congr rfl fun k _ => if_pos (fixed k)
            _ = _ := by simp
        · rw [if_neg he]
          exact sum_eq_zero fun k _ => if_neg (by rw [fixed k]; exact he)
      simp only [Input.pad,Sum.elim_inr]
      simp only [ht,sum_ite_eq',mem_univ,if_true]
  rw [hh,← add_assoc,vacant,Nat.add_sub_of_le (h a)]

lemma pad_equal (h : ∀ u, ∑ i ∈ atHub D.node u, value (D.side i) = 0)
    (G : SimpleGraph V) (T : Finset V) (p : V → V → Bool) (Q : Finset (Option U)) :
    (D.pad G T p).Equal Q := by
  apply balanced
  intro u
  rw [atHub,sum_filter,Fintype.sum_sum_type]
  simpa [pad,atHub,sum_filter] using h u

end LinearArboricity.Terminal.Project.Input
