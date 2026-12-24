import LinearArboricity.Tally

/-! Collected arcs (§9). A vertex may be split into any number of bins.
One auxiliary arc per bin records the signed total at that bin. -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

universe u v w

variable {E : Type u} {V : Type v} {W : Type w} [Fintype E] [Fintype V] [Fintype W]

omit [Fintype W] in
theorem net_comp (s t : E → V) (u : V → W) (f : E → ℝ) (x : W) :
    net (u ∘ s) (u ∘ t) f x = tally u (net s t f) x := by
  rw [net_eq,tally_comp,tally_comp,tally,tally,tally,← sum_sub_distrib]
  exact sum_congr rfl fun v _ => by rw [net_eq]; split <;> simp

def sink (t : E → V) (W : Type w) : E ⊕ V → V ⊕ W :=
  Sum.elim (Sum.inl ∘ t) Sum.inl

omit [Fintype W] in
theorem net_bin (s t : E → V) (u : V → W) (f : E ⊕ V → ℝ) (v : V) :
    net (Sum.map s u) (sink t W) f (.inl v) =
      net s t (fun e => f (.inl e)) v - f (.inr v) := by
  rw [net_eq, tally_inl, net_eq]
  simp [tally,sink,Fintype.sum_sum_type,sub_add_eq_sub_sub]

omit [Fintype W] in
theorem net_all (s t : E → V) (u : V → W) (f : E ⊕ V → ℝ) (x : W) :
    net (Sum.map s u) (sink t W) f (.inr x) = tally u (fun v => f (.inr v)) x := by
  rw [net_eq,tally_inr]
  simp [tally,sink,Fintype.sum_sum_type]

/-- Rounding preserves the original balances at W and rounds each bin
balance at V to its floor or ceiling. Signs on the auxiliary arcs are
unrestricted, so bins need not contain just one orientation. -/
theorem collected (s t : E → V) (u : V → W) (f : E → ℝ)
    (hi : ∀ x, ∃ a : ℤ, net (u ∘ s) (u ∘ t) f x = a) :
    ∃ (g : E → ℤ) (b : V → ℤ),
      (∀ e, g e = ⌊f e⌋ ∨ g e = ⌈f e⌉) ∧
      (∀ v, b v = ⌊net s t f v⌋ ∨ b v = ⌈net s t f v⌉) ∧
      (∀ v, net s t (fun e => (g e : ℝ)) v = b v) ∧
      ∀ x, net (u ∘ s) (u ∘ t) (fun e => (g e : ℝ)) x = net (u ∘ s) (u ∘ t) f x := by
  let F : E ⊕ V → ℝ := Sum.elim f (net s t f)
  have hn : ∀ x, ∃ a : ℤ, net (Sum.map s u) (sink t W) F x = a := by
    rintro (v | x)
    · rw [net_bin]
      exact ⟨0, by simp [F]⟩
    · rw [net_all]
      simpa only [net_comp] using hi x
  obtain ⟨G,hr,he⟩ := round_arcs (Sum.map s u) (sink t W) F hn
  have hb (v : V) : net s t (fun e => (G (.inl e) : ℝ)) v = G (.inr v) := by
    have hh := he (.inl v)
    rw [net_bin,net_bin] at hh
    exact sub_eq_zero.mp (hh.trans (by simp [F]))
  refine ⟨fun e => G (.inl e), fun v => G (.inr v), fun e => hr (.inl e),
    fun v => hr (.inr v), hb, fun x => ?_⟩
  have hh := he (.inr x)
  rw [net_all,net_all] at hh
  rw [net_comp,net_comp,funext hb]
  exact hh

end LinearArboricity.Balance
