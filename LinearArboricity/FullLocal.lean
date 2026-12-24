import LinearArboricity.FullLocalCount
import LinearArboricity.CopySpread
import LinearArboricity.WalkTransfer
import LinearArboricity.FullLocalRequests
import LinearArboricity.FullLocalComponent
import LinearArboricity.FullLocalPermit
import LinearArboricity.FullLocalFragments
import LinearArboricity.FullLocalSigns

/-! Local claims of §9 at the paper's bounds. The primed case has
no tags, so each raw edge has its own independent sign. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity

namespace Separation

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {U X : Finset V}
    {r : V → ℕ} {k g : ℕ}

theorem request_bounds (hc : ∀ v, (critical G F U X r g v).card ≤ 2)
    (ht : ∀ v, G.degree v ≤ 2*k) :
    let C := pairs G F U X r g
    ∃ f, ProperOn C univ f ∧ ∀ v,
      ((incoming C f v 0).card : ℝ) ≤ k + 16 ∧
      ((incoming C f v 1).card : ℝ) ≤ 3 * k / 4 + 16 ∧
      ((incoming C f v 2).card : ℝ) ≤ (k:ℝ) / 4 + 16 :=
  (pair_conflicts hc ht).requests

end Separation

namespace Terminal.Trace
open Directions

variable {V E F A : Type*} {G : SimpleGraph V} {P : Sequence G}
    {B : Board G F} {l m d : ℕ}

theorem Raw.free_eligible (R : Raw B E A l m)
    (hg : Girth G (17*l)) (hp : P.len = l) (hl : 2 < l)
    (hx : P.Eligible R.rule R.choice)
    (hu : ∀ e ∈ G.edgeSet, ∀ e' ∈ G.edgeSet, B.sign e = B.sign e' → R.id e = R.id e') :
    ((range l).image (B.label P)).card = l := by
  have he : Set.InjOn (B.label P) ↑(range l) := by
    intro i hi j hj he
    have hi := (mem_range.mp hi).trans_eq hp.symm
    have hj := (mem_range.mp hj).trans_eq hp.symm
    exact R.distinct_positions hg hp.le (by omega) hx hi hj
      (hu _ (P.adj i hi) _ (P.adj j hj) he)
  rw [card_image_of_injOn he,card_range]

theorem Raw.many_free (R : Raw B E A l m) (hg : Girth G (17*l))
    (hl : 2 < l) (ht : 3 * log d ^ 3 < l)
    (hp : P.len = l) (hx : P.Eligible R.rule R.choice)
    (hu : ∀ e ∈ G.edgeSet, ∀ e' ∈ G.edgeSet, B.sign e = B.sign e' → R.id e = R.id e') :
    3 * log d ^ 3 < (((range l).image (B.label P)).card : ℝ) := by
  rwa [R.free_eligible hg hp hl hx hu]

end Terminal.Trace

end LinearArboricity
