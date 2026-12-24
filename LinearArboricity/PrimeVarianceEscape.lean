import LinearArboricity.PrimeVarianceShare
import LinearArboricity.PaymentExits
import LinearArboricity.WaitingEscape

/-! Escape mass in a single group, with the original expander
family of the stage and the physical tag counts in that group. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Body Waiting

universe u

variable {V I : Type u} [Fintype V] [Fintype I] {b : Setup V} {i : b.Time}
    {s : Position b i.val} {D : b.Tasks i} {k r : ℕ} {A : b.BodyID → I → V → ℕ}
    {B : Finset b.BodyID}

theorem group_escape (m : Matches (i := i) b.P b.Q s.D D)
    (h : Book D (fun j => b.tags j i) b.d (b.quota i) (b.time i) A k r)
    (f : FamilyBook D (fun j => b.tags j i) b.d ⌊L2 b.d^25⌋₊ A k)
    (hr : 2^r*k = b.ks.get i) (hk : log b.w / 2 ≤ k)
    (ht : b.θ ≤ 1) (he : 8 * iota b.w ≤ Body.eta b.ρ b.θ) (j : I) (hb : small b B)
    (hf : ∀ v, ∑ t ∈ B, A t j v ≤ 2*k) :
    (∑ v, ((∑ t ∈ B, A t j v : ℕ) : ℝ)) ≤ 201/100 * (k:ℝ) * (∑ t ∈ B, weight b.d (D t).J) ∧
    Body.eta b.ρ b.θ * (k:ℝ) * (∑ t ∈ B, weight b.d (D t).J) ≤
      ∑ v, ((∑ t ∈ B, A t j v : ℕ) : ℝ) * (1 - ((∑ t ∈ B, A t j v : ℕ) : ℝ)/(2*k)) := by
  have hs : Body.Small b.d b.θ (B.image Subtype.val) := by
    unfold Body.Small
    rw [underlying_total m]
    simp_rw [m.body]
    exact hb
  have hw : total b.d (B.image Subtype.val) ≤ 2*b.d := by
    rw [underlying_total m]
    simp_rw [m.body]
    exact hb.upper ht
  obtain ⟨_,ha,hm,hv⟩ := variance m h f hr hk j hw
  rw [← underlying_total m]
  simp_rw [family_add] at ha hv
  refine ⟨hm,Terminal.group_escape h.positive (fun v => ?_) ?_
    (mass_total b.d (B.image Subtype.val)) b.scales.iota_pos ?_ he ha hv ?_⟩
  · exact_mod_cast hf v
  · exact (b.prepared.bundle.family.restrict (underlying_sub B)).mass_bound
      b.large.regular b.prepared.bounded
  · linarith only [b.scales.iota_bound]
  · exact b.prepared.escape _ (underlying_sub B) hs

end LinearArboricity.Channel
