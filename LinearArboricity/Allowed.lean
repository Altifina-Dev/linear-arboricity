import LinearArboricity.SigmaLast
import LinearArboricity.MakeParent

/-! Initial, transition and terminal assertions for the potential.
Edges assigned to a child cannot be assigned again to its sibling. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential Scale

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {E : Finset (Sym2 V)}
    {D K j g : ℕ} {a α k m : ℝ}

def Allowed (G : SimpleGraph V) (E : Finset (Sym2 V)) (D g j : ℕ) (m k : ℝ) : Prop :=
  ∀ y, phi G y (excess D) g E (sigma D j m k) ≤ beta D j

theorem Allowed.first (h : Start G D) (hd : (0 : ℝ) < D) (hm : 0 < m)
    (hu : m ≤ L2 D^2) (hk : (D : ℝ) / L2 D ≤ k) :
    Allowed G E D (girth D) 0 m k := by
  intro y
  have hp := (div_pos hd (show 0 < L2 D from exp_pos _)).trans_le hk
  simpa only [beta,Nat.cast_zero,mul_zero,zero_mul,add_zero,initialBound] using
    h y E _ (sigma_pos D 0 hm hp) (sigma_first D hu hk hd)

theorem Allowed.next (h : Allowed G E D g j m k) (p : Pool.Large D)
    (hd : Transfer.Large K D) (hg : g ≤ girth D)
    (hm : 0 < m) (hk : 0 < k) (hl : 1/4 ≤ α) (hu : α ≤ 3/4)
    {z u : Sym2 V → Bool} {M F : Finset (Sym2 V)}
    (ha : Second G E M (excess D) g (log D) (beta D j)
      (fun i => sigma D (j+1) m (share α i * k)) z u)
    {i : Bool} (hs : F ⊆ E)
    (he : ∀ e ∈ F, e ∉ M ∧ (z e ∨ u e = i)) :
    Allowed G F D g (j+1) m (share α i * k) := by
  intro y
  rw [beta_step]
  exact (make_parent p hd hg hm hk hl hu h).child ha hs he y

theorem Allowed.last (h : Allowed G E D g j m m) (d : Transfer.Large K D)
    (hj : (j : ℝ) ≤ log D ^ 2) (hm : 0 < m) {x : V} {H : SimpleGraph V}
    (hle : H ≤ G) (hE : ∀ e ∈ H.edgeSet, e ∈ E)
    {U : Finset V} (hr : Returns H x g U) : U.card < 2 * excess D :=
  scarce d hj hm hle hE (h x) hr

end LinearArboricity.Splitting
