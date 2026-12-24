import LinearArboricity.Diffusion
import Mathlib.Topology.Sequences

/-! Compactness is enough to pass from the finite correction estimates
to exact sums. No inverse of a transition matrix is assumed. -/

open Finset
open scoped Classical

namespace LinearArboricity.Diffusion

universe u

variable {V : Type u} [Fintype V] {T R : V → V → ℝ} {a b d δ : ℝ} {m n : ℕ}

open Filter Topology

theorem limit {f : V → ℝ} (C : ℕ → V → ℝ)
    (hb : ∀ k x, |C k x| ≤ b)
    (ht : ∀ x, Tendsto (fun k => C k x + act T (C k) x) atTop (𝓝 (f x))) :
    ∃ z : V → ℝ, (∀ x, |z x| ≤ b) ∧ ∀ x, z x + act T z x = f x := by
  let S := Set.Icc (fun _ : V => -b) (fun _ => b)
  have hc : IsCompact S := isCompact_Icc
  have hm (n) : C n ∈ S :=
    ⟨fun x => (abs_le.mp (hb n x)).1,fun x => (abs_le.mp (hb n x)).2⟩
  obtain ⟨z,hz,φ,hφ,h⟩ := hc.tendsto_subseq hm
  have he (x : V) : Tendsto (fun i => C (φ i) x) atTop (𝓝 (z x)) :=
    tendsto_pi_nhds.mp h x
  refine ⟨z,fun x => abs_le.mpr ⟨hz.1 x,hz.2 x⟩,?_⟩
  intro x
  have ha : Tendsto (fun i => act T (C (φ i)) x) atTop (𝓝 (act T z x)) :=
    tendsto_finset_sum _ (fun y _ => (he y).const_mul (T x y))
  exact tendsto_nhds_unique ((he x).add ha) ((ht x).comp hφ.tendsto_atTop)

end LinearArboricity.Diffusion
