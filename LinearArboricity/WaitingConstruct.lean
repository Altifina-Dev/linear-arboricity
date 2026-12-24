import LinearArboricity.WaitingLinkWindow

/-! Terminal fragments and trace tests at the unprimed scales.
We exclude cycles through length d^5, which also suffices for
the shorter target length of the proposition. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Scale Transfer Sequence Directions Trace Signs LocalLemma Sampling

universe u

variable {V W E : Type u} {J U : Type*} [Fintype W] [Fintype V] [Fintype E] [Fintype J]
    {G : SimpleGraph W} {d K k : ℕ} {g : Ends E V} {c : Ends E Bool}
    {S : Finset E} {s : E → Bool} {hub : V → Prop} {raw : Sym2 W → E}
    {P : V → J} {w : J → ℝ}

lemma powers (hd : Transfer.Large K d) (hk : r0*12+6 ≤ K) :
    d^5+1 ≤ d^K ∧ 6*d^3+1 < d^5 ∧ d ≤ d^5 ∧ Free.target d ≤ d^5 := by
  have ht := hd.cover.degree
  have hp : 0 < d := by omega
  have h1 : d ≤ d^5 := by simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 5)
  have h2 := Nat.mul_le_mul_left (d^5) ht
  have h3 := Nat.mul_le_mul_left (d^3) ht
  have he : 0 < d^3 := pow_pos hp _
  refine ⟨le_trans ?_ (Nat.pow_le_pow_right hp (show 6 ≤ K by omega)),
    lt_of_lt_of_le ?_ (Nat.pow_le_pow_right hp (by decide : 4 ≤ 5)),h1,?_⟩
  · rw [pow_succ d 5]
    omega
  · rw [pow_succ d 3]
    omega
  · have hr : 10 ≤ r0 := by decide
    have hu := (pow_le_pow_right₀ hd.growth.log_degree.le (show 10 ≤ K + r0 by omega)).trans
      hd.growth.log_le
    have hv : L2 d ≤ d := by simpa using power_bound hd (by decide : 1 ≤ 1000)
    refine Nat.ceil_le.mpr ?_
    rw [Nat.cast_pow]
    refine le_trans ?_ (pow_le_pow_right₀ hd.one (by decide : 2 ≤ 5))
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hu.trans hv) (Nat.cast_nonneg _)

noncomputable def traceCost (d : ℕ) :=
  Trace.cost (d^5) ((2*blockSize d 100^2+6*d^3+1)*(2*d^(r0*12))) ⌈(log d)^3⌉₊

lemma traceCost_le (hd : Transfer.Large K d) (hk : r0*12+6 ≤ K) :
    traceCost d ≤ exp (-(2/3)*(log d)^3) :=
  Trace.cost_le (powers hd hk).1 (cost_polynomial hd hk)
    (le_trans (by decide) hd.cover.degree) (Free.log_control hd) (Nat.le_ceil _)

abbrev Construction (g : Ends E V) (c : Ends E Bool) (S : Finset E)
    (hub : V → Prop) (P : V → J) (w : J → ℝ) (k d : ℕ)
    (G : SimpleGraph W) (raw : Sym2 W → E) (U : Type*)
    (label : E → Label E) (sign : E → Bool) :=
  Linked g c S hub P w k (d^3) (blockSize d 50) (hubThreshold d) G raw U (blockSize d 100 ^ 2)
    (blockSize d 500) ⌈(log d)^3⌉₊ (d^(r0*12)) (d^5) label sign

theorem construct (U : Type*) (hd : Transfer.Large K d) (hk : r0*12+6 ≤ K)
    (hdeg : ∀ v, G.degree v ≤ 4) (route : Routes G raw (d^(r0*12)))
    (hi : ∀ e ∈ G.edgeSet, raw e ∈ S)
    (hu : ∀ v, degree g S v ≤ d^K)
    (hs : ∀ v, hub v → ∑ e ∈ S, contribution g c v e (s e) = 0)
    (hw : ∀ j, 0 ≤ w j) (hP : ∀ j, (hubs hub P j).card ≤ k)
    (hu' : ∀ v, hub v → (degree g S v : ℝ) ≤ 2*w (P v))
    (hg : Girth G (blockSize d 1000)) :
    ∃ label sign, Construction g c S hub P w k d G raw U label sign := by
  obtain ⟨hN,hN',hn,_⟩ := powers hd hk
  have ht := hd.cover.degree
  have h : 0 < d := by omega
  have hl := (length_estimates hd (by decide : 1 ≤ 500)).2.2
  have hl' := (length_estimates hd (by decide : 1 ≤ 50)).2.2
  have he := budget hd (Nat.pow_le_pow_right h (show r0*12 ≤ K by omega)) le_rfl hN hn
  have hg' : Girth G (17*blockSize d 500) := by
    have hh := blockSize_gap hd (by decide : 500 < 1000)
    exact fun v q hq => lt_of_le_of_lt (by omega) (hg v q hq)
  have hh := blockSize_gap hd (by decide : 100 < 500)
  exact link_and_cut U hdeg route hi hu he hs hw hP hu' (pow_pos h _) (by omega)
    hN' hg' (by omega) (Nat.ceil_pos.mpr (pow_pos hd.pos _)) (by omega)
    (links_long hd) (links_short hd)

end LinearArboricity.Terminal.Links
