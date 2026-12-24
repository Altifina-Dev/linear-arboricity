import LinearArboricity.CutTransferExitStart
import LinearArboricity.WaitingTrialDecision

/-!
Only the tags of the family have a nonzero score. In the chosen
color, at most one tag can lie in the positive part. If the score
is positive there is exactly one tag of the family, and every real
edge at this vertex lies in the other part.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.Outlet
open Payment Cycles.StageRanks Directions Scale Project

universe u

variable {V J W U : Type u} {E : Type*} [Fintype V] [Fintype J] [Fintype W]
    [Fintype U] [Fintype E] {G : W → SimpleGraph V} {T Z : Finset (W × V)}
    {D : Input (W × V) E U} {tags : J → W → V → Finset E}
    {p : W × V → W × V → Bool} {P : U → J} {w : J → ℝ} {Q : Finset (Option U)}
    {k d : ℕ} {q t β ε : ℝ} {task : J → Payment.Task V k} {X : Finset V}
    {C : W → Bool → SimpleGraph V} {z : E → Bool}
    {F : Fin k → SimpleGraph V} {b : J → Fin k → V → ℕ} {j : Fin k}
    {A : Finset J} {i : W} {v : V} {α : Bool}

noncomputable def pointsAt (D : Input (W × V) E U) (e : E) : ℝ :=
  if (D.place e).2 then 1 else -1

omit [Fintype V] [Fintype W] [Fintype U] [Fintype E] in
lemma positive_tag {B : Finset E}
    (hu : ∀ a ∈ B, (D.place a).2 = true → ∀ e ∈ B, (D.place e).2 = true → a = e)
    (h : 0 < ∑ e ∈ B, pointsAt D e) :
    ∃ a ∈ B, (D.place a).2 = true ∧ B.card = 1 ∧ ∑ e ∈ B, pointsAt D e ≤ 1 := by
  obtain ⟨a,ha,h₀⟩ : ∃ a ∈ B, (D.place a).2 = true := by
    by_contra! hh
    exact h.not_ge (sum_nonpos fun a ha ↦ by simp [pointsAt,hh a ha])
  have he : B.erase a = ∅ := by
    by_contra hn
    have h₁ (e) (he : e ∈ B.erase a) : pointsAt D e = -1 := by
      have hh := mem_erase.mp he
      exact if_neg fun ht ↦ hh.1 (hu _ hh.2 ht a ha h₀)
    rw [← add_sum_erase _ _ ha,sum_congr rfl h₁,sum_const,nsmul_eq_mul] at h
    have hh : (1:ℝ) ≤ (B.erase a).card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
    rw [pointsAt,if_pos h₀] at h
    linarith
  have hh : B = {a} := by rw [← insert_erase ha,he]; rfl
  exact ⟨a,ha,h₀,by simp [hh],by simp [hh,pointsAt,h₀]⟩

omit [Fintype J] in
lemma one_start (h : Project.Result G D tags p P w Z Q d k q t β ε task X C z)
    (hc : C i α = F j) (hv : (i,v) ∈ Z) (B : Finset E)
    (hb : ∀ a ∈ B, (D.place a).1 = (i,v))
    (hm : (B.filter fun a ↦ z a = α).card = ∑ l ∈ A, b l j v)
    (hr : ∀ u, Returning (F j) (occupied b j A) (window d) v u → p (i,v) (i,u) = true) :
    (∑ e ∈ B.filter (fun a ↦ z a = α), pointsAt D e) ≤
      if v ∈ starts F b j A d then 1 else 0 := by
  by_cases hs : 0 < ∑ e ∈ B.filter (fun a ↦ z a = α), pointsAt D e
  · have hu : ∀ a ∈ B.filter (fun a ↦ z a = α), (D.place a).2 = true →
        ∀ e ∈ B.filter (fun a ↦ z a = α), (D.place e).2 = true → a = e := by
      intro a ha h₀ e he h₁
      obtain ⟨ha,h₂⟩ := mem_filter.mp ha
      obtain ⟨he,h₃⟩ := mem_filter.mp he
      exact h.paired a e (by rw [hb a ha]; exact hv)
        (Prod.ext ((hb a ha).trans (hb e he).symm) (h₀.trans h₁.symm)) (h₂.trans h₃.symm)
    obtain ⟨a,ha,h₀,h₁,h₂⟩ := positive_tag hu hs
    obtain ⟨ha,h₃⟩ := mem_filter.mp ha
    have he : v ∈ starts F b j A d := by
      refine mem_filter.mpr ⟨mem_univ _,hm.symm.trans h₁,fun u hu hr' ↦ ?_⟩
      exact h.separate a i v u (hb a ha) hv (by rw [h₃,hc]; exact hu) ((hr u hr').trans h₀.symm)
    rw [if_pos he]
    exact h₂
  · exact (not_lt.mp hs).trans (by split <;> norm_num)

end LinearArboricity.Terminal.Outlet
