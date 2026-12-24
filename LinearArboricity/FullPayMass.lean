import LinearArboricity.FullPayChoice

/-! Payment loss measured at the newly blocked vertices. In particular
each side of every individual color is charged against its own mass. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {c : ColorsAt b i s A}

namespace Moves

variable (z : Moves c W)

theorem new_mass {I : Type*} [Fintype I] {μ : I → V → ℝ} {N : I → ℝ} {r : ℕ}
    (hμ : Protect.Measures μ N r b.d) (hu : Protect.Intervals μ b.d 8 z.U)
    (hr : r ≤ 8) (a : I) :
    ∑ v ∈ z.X \ c.X, μ a v ≤ 8192 * (10*b.C * fee b.d b.w i.val) * N a := by
  have hd : 2 ≤ b.d := by exact_mod_cast b.transfer.two
  have hm : Protect.Measures μ N 8 b.d :=
    ⟨hμ.range,hμ.bound,hμ.large,fun v => (hμ.overlap v).trans
      (Nat.pow_le_pow_right (by omega : 0 < b.d) hr)⟩
  have he : z.X \ c.X ⊆ Job.blocked c.M z.x := by
    intro v hv
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
    exact (mem_union.mp hv).resolve_left hn
  exact (sum_le_sum_of_subset_of_nonneg he fun v _ _ => (hm.range a v).1).trans
    (z.paid.toChosen.protected_mass hm hu a)

theorem new_side_mass (hu : Protect.Intervals (payMeasures c W) b.d 8 z.U)
    (x : Bool) (a : b.BodyID × b.Ink i) :
    ∑ v ∈ z.X \ c.X, colorSide c.T x a v ≤
      8192 * (10*b.C * fee b.d b.w i.val) * ∑ v, colorSide c.T x a v :=
  z.new_mass (z.paid.inputs.protect_side c.frame.supported x)
    (payment_side hu x) (by decide) a

theorem new_side_tags (hu : Protect.Intervals (payMeasures c W) b.d 8 z.U)
    (j : b.BodyID) (k : b.Ink i) (Y : Finset V) (hy : Y = (c.T j).A ∨ Y = (c.T j).B) :
    ∑ v ∈ Y ∩ (z.X \ c.X), ((c.T j).tag k v : ℝ) ≤
      8192 * (10*b.C * fee b.d b.w i.val) * ∑ v ∈ Y, ((c.T j).tag k v : ℝ) := by
  obtain ⟨x,hx⟩ : ∃ x : Bool, (if x then (c.T j).A else (c.T j).B) = Y := by
    rcases hy with rfl|rfl
    · exact ⟨true,rfl⟩
    · exact ⟨false,rfl⟩
  have hh := z.new_side_mass hu x (j,k)
  simp only [colorSide,hx,Waiting.tags_sum,univ_inter,Nat.cast_one,mul_one] at hh
  rw [inter_comm]
  linarith only [hh]

end Moves
end LinearArboricity.Payment
