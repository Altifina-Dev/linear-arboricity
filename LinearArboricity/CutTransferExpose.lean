import LinearArboricity.CutTransferAbstract

/-! Removing abstract pairs on one set of ports leaves paths pairing just those ports. -/

open Finset Equiv
open scoped Classical

namespace LinearArboricity.Cut.Join

variable {U : Type*} [Fintype U] {p q : U → U} {S : Finset U}

theorem outside (hp : Pairing p) (hq : Function.Involutive q)
    (hs : ∀ x, q x = x ↔ x ∈ S) :
    ∃ r : S → S, Pairing r ∧ ∀ g, Stable p g → Stable q g →
      Stable r (fun x ↦ g x) := by
  let e : Perm U := hp.inverse.toPerm.trans hq.toPerm
  have he (x : U) : e x = q (p x) := rfl
  choose r n hr hn using hit e (fun x : S ↦ (x:U))
  have hi (x : S) (m) (hm : m < n x) : (e^(m+1)) (x:U) ∉ S :=
    fun hu ↦ hn x m hm ⟨_,hu⟩ rfl
  have hd (x : U) : q x ∈ S ↔ x ∈ S := by
    rw [← hs, ← hs,hq x,eq_comm]
  have rev (x : S) (i j : ℕ) (h : i+j = n x + 1) :
      (e^j) (r x : U) = q ((e^i) x) := by
    induction j generalizing i with
    | zero =>
      rw [pow_zero, show i = n x + 1 by omega,hr,(hs _).mpr (r x).property]
      rfl
    | succ j ih =>
      rw [pow_succ' e j,Perm.mul_apply,ih (i+1) (by omega),pow_succ' e i,Perm.mul_apply,
        he,he,hq _,hp.inverse _]
  have back (x : S) : (e^(n x+1)) (r x : U) = x := by
    rw [rev x 0 _ (by omega),pow_zero,Perm.one_apply,(hs _).mpr x.property]
  have inv : Function.Involutive r := by
    intro x
    have le : n (r x) ≤ n x := by
      by_contra! h
      exact hn (r x) (n x) h x (back x)
    have hh : n (r x) = n x := by
      by_contra hn'
      have hi' := hr (r x)
      rw [rev x (n x-n (r x)) _ (by omega)] at hi'
      apply hi x (n x - n (r x) - 1) (by omega)
      rw [show n x - n (r x) - 1 + 1 = n x-n (r x) by omega,← hd,hi']
      exact (r (r x)).property
    apply Subtype.ext
    rw [← hr,hh,back]
  have free (x : S) : r x ≠ x := by
    intro h
    let m := n x / 2
    rcases (by unfold m; omega : n x = m+m ∨ n x = m+m+1) with hm | hm
    · have hh := rev x m (m+1) (by omega)
      rw [h,pow_succ' e m,Perm.mul_apply,he] at hh
      exact hp.free _ (hq.injective hh)
    · have hh := rev x (m+1) (m+1) (by omega)
      rw [h] at hh
      exact hi x m (by omega) ((hs _).mp hh.symm)
  refine ⟨r,⟨inv,free⟩,fun g h₁ h₂ x ↦ ?_⟩
  have hg (j : ℕ) : g (x:U) = g ((e^j) x) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',Perm.mul_apply,he]
      exact ih.trans ((h₁ _).trans (h₂ _))
  exact (hg _).trans (congrArg g (hr x))

omit [Fintype U] in
theorem expose (a : Pairing q) (h : ∀ x, q x ∈ S ↔ x ∈ S) :
    Function.Involutive (fun x ↦ if x ∈ S then x else q x) ∧
    ∀ x, (if x ∈ S then x else q x) = x ↔ x ∈ S := by
  constructor
  · intro x
    by_cases hx : x ∈ S <;> simp [hx,h,a.inverse _]
  · intro x
    by_cases hx : x ∈ S <;> simp [hx,a.free]

end LinearArboricity.Cut.Join
