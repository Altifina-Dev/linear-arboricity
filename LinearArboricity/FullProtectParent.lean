import LinearArboricity.FullProtectMove

/-! Side protection passes from pairs to arbitrary linear combinations
with nonnegative coefficients. Here we recover each original group
using the common ancestry map for the colors. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Terminal Terminal.Project
  Terminal.Links Terminal.Directions Terminal.Sequence Terminal.Free.Slots

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n m z c : ℕ}
    {I U : Type u} [Fintype I]

open Sockets

variable {σ : Spec V} {S : Bag V}


namespace Activated

variable {R : I → Bag V}

lemma Protected.parents
    {t : ColorsAt b i s A} {F : b.Ink i → Bag V} {leaf : b.Ink i → I}
    {L : I → SimpleGraph V} {T : b.BodyID → I → V → Finset U} {X : Finset V}
    (h : Protected D X t F leaf) (hd : Endgame.Descent L T X R t F leaf k) :
    SideLoss D (Endgame.multiplicity T) (t.X \ X) b.d := by
  obtain ⟨n,W,Z,B,_,_,_,q,_,f,_,hl,hq,hc⟩ := h
  intro j w Y hy
  let g (u : I) := if u = w then (1:ℕ) else 0
  have he (v : V) :
      ∑ u, (g (f u):ℝ) * Endgame.multiplicity q.tags j u v =
        (Endgame.multiplicity T j w v:ℝ) := by
    have hh := hd.totals j v g
    simp_rw [hl] at hh
    have hx := (hq.totals j v (fun u => g (f u))).symm.trans hh
    simp [g] at hx
    unfold Endgame.multiplicity
    have hz : ∑ u, g (f u) * (q.tags j u v).card = (T j w v).card := by
      simpa only [g,ite_mul,one_mul,zero_mul] using hx
    exact_mod_cast hz
  simp_rw [← he]
  exact hc.weighted j Y hy univ (fun u => (g (f u):ℝ)) (fun _ => Nat.cast_nonneg _)

end Activated
end LinearArboricity.Channel
