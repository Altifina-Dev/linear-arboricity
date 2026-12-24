import LinearArboricity.Orient

/-! The orientation required in §9.1. Every vertex is exactly balanced,
and the two counts in every category differ by at most one. -/

open Finset
open scoped Classical

namespace LinearArboricity.Signs

open Balance

universe u v w
variable {V : Type u} {E : Type v} {C : Type w} [Fintype E] [Fintype V] [Fintype C]

def bins (g : Ends E V) (cat : Ends E C) : Ends E (V × C) := fun e b => (g e b,cat e b)

theorem balanced_orientation (g : Ends E V) (cat : Ends E C) (he : EvenAt g univ) :
    ∃ b : E → Bool, (∀ x, 2 * outgoing g b x = degree g univ x) ∧
      ∀ z, 2 * outgoing (bins g cat) b z ≤ degree (bins g cat) univ z + 1 ∧
        degree (bins g cat) univ z ≤ 2 * outgoing (bins g cat) b z + 1 := by
  let L := bins g cat
  obtain ⟨f,a,hf,ha,hv,hu⟩ := collected (zeroEnd L) (oneEnd L) Prod.fst
    (fun _ => 1 / 2) (half_integral g he)
  have hc (e) : f e = 0 ∨ f e = 1 := by
    have hh := hf e
    norm_num at hh
    exact hh
  refine ⟨direction f, fun x => ?_, fun z => ?_⟩
  · have hh := half_net g x
    have heq : net (zeroEnd g) (oneEnd g) (fun e => (f e : ℝ)) x =
        net (zeroEnd g) (oneEnd g) (fun _ => 1/2) x := hu x
    rw [← heq, ← out_net g hc] at hh
    exact_mod_cast hh
  · apply near_half (ha z)
    rw [out_net L hc, hv]
    linarith only [half_net L z]

end LinearArboricity.Signs
