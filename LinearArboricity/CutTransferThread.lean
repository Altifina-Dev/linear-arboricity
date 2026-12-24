import LinearArboricity.CutTransferMerge

/-! A sequence of switches between a fixed track and each of the other tracks. -/

open Finset Equiv
open scoped Classical

namespace LinearArboricity.Cut.Router

variable {I U : Type*} [Fintype I] {k : ℕ} {a b : I} {p : Perm I}

def Transfers (s x y x' y' : Bool) :=
  if s then x = y' ∧ y = x' else x = x' ∧ y = y'

theorem thread (p : Perm I) (a : I) (b : Fin k → I) (hb : Function.Injective b)
    (ha : ∀ i, b i ≠ a) :
    ∃ (s : Fin k → Bool) (q : Perm I),
      (∀ i, Same q a (b i)) ∧ (∀ x, x ≠ a → (∀ i, x ≠ b i) → q x = p x) ∧
      ∀ (f : I → Bool) (g : Fin (k+1) → Bool), g (Fin.last k) = f (p a) →
        (∀ i : Fin k, Transfers (s i) (g i.castSucc) (f (b i)) (g i.succ) (f (p (b i)))) →
        g 0 = f (q a) ∧ ∀ i, f (b i) = f (q (b i)) := by
  induction k with
  | zero =>
    refine ⟨fun _ ↦ false,p,fun i ↦ Fin.elim0 i,fun _ _ _ ↦ rfl,fun _ _ he _ ↦ ?_⟩
    exact ⟨he,fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨s,q,hs,hq,hf⟩ := ih (fun i ↦ b i.succ)
      (fun _ _ he ↦ Fin.succ_injective _ (hb he)) (fun _ ↦ ha _)
    obtain ⟨t,ht,hr⟩ := setting q a (b 0)
    have h₀ : q (b 0) = p (b 0) :=
      hq _ (ha _) (fun i he ↦ (Fin.succ_ne_zero i) (hb he).symm)
    have hx (x : I) (hx : x ≠ a) (hy : x ≠ b 0) :
        (flipped a (b 0) t).trans q x = q x := by
      cases t <;> simp [flipped,swap_apply_of_ne_of_ne hx hy]
    refine ⟨Fin.cons t s, (flipped a (b 0) t).trans q, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ht
      | succ i => exact hr _ (hs i)
    · intro x hn hm
      exact (hx x hn (hm _)).trans (hq _ hn (fun i ↦ hm i.succ))
    · intro f g he hg
      obtain ⟨hf',hh⟩ := hf f (fun i ↦ g i.succ) he (fun i ↦ by
        simpa only [Fin.cons_succ, Fin.succ_castSucc] using hg i.succ)
      have hd := hg 0
      rw [Fin.cons_zero, Fin.castSucc_zero] at hd
      rw [hf'] at hd
      have he' : g 0 = f ((flipped a (b 0) t).trans q a) ∧
          f (b 0) = f ((flipped a (b 0) t).trans q (b 0)) := by
        cases t <;> simpa [Transfers,flipped,h₀] using hd
      refine ⟨he'.1, fun i ↦ ?_⟩
      cases i using Fin.cases with
      | zero => exact he'.2
      | succ i =>
        rw [hx _ (ha _) (fun h ↦ (Fin.succ_ne_zero i) (hb h))]
        exact hh i

theorem settings (p : Perm (Fin (k+1))) :
    ∃ s : Fin k → Bool, ∀ f g : Fin (k+1) → Bool, g 0 = f 0 → g (Fin.last k) = f (p 0) →
      (∀ i : Fin k, Transfers (s i) (g i.castSucc) (f i.succ) (g i.succ) (f (p i.succ))) →
      (∀ i, f i = f 0) ∧ ∀ i, g i = f 0 := by
  obtain ⟨s,q,hs,_,hf⟩ := thread p 0 Fin.succ (Fin.succ_injective _) Fin.succ_ne_zero
  refine ⟨s, fun f g h₀ he hg ↦ ?_⟩
  obtain ⟨ha,hb⟩ := hf f g he hg
  have hi : ∀ i, f i = f (q i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact h₀.symm.trans ha
    | succ i => exact hb i
  have hc : ∀ i, f i = f 0 := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact (hs i f hi).symm
  refine ⟨hc, fun i ↦ ?_⟩
  induction i using Fin.induction with
  | zero => exact h₀
  | succ i ih =>
    have hh := hg i
    unfold Transfers at hh
    split at hh
    · exact hh.2.symm.trans (hc _)
    · exact hh.1.symm.trans ih

end LinearArboricity.Cut.Router
