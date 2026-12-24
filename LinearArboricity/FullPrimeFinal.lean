import LinearArboricity.FullPrimeOutput
import LinearArboricity.PrimeFinal

/-! The marked primed procedure. The separation threshold is fixed
first, then a smaller upper bound on the blocked fraction. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime.Marked

open Separation Terminal Sockets

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m n z : ℕ}
    {G H L M T U : SimpleGraph V} {X Y W Z : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η s : ℝ} {i : Fin 3}
    {J : Type u} [Fintype J] {F D E : J → SimpleGraph V} {f : J → V → Fin 3}

variable {σ : Spec V} {S : Bag V} {P : J → Bag V}

theorem three (b : Books G H L M X A μ N s T U W F)
    (h : Input G H L M X A μ N d p k η a)
    (hd : Transfer.Large 6 d) (hp : Transfer.Large r p) (hr : Transfer.r0*12+1 ≤ r)
    (hz : z = 8*(2^l*2)) (hn : 100 ≤ 2^l*2) (hl : 20000 ≤ log z)
    (hc : Fintype.card J * z = k)
    (hP : Distribution S P) (ht : ∀ j, Ready σ (P j) (F j) (E j) W p z)
    (hs : s + 2/log p^3 + 2/log p^3 + 2/log p^3 + 2/log p^3 ≤ 1/log p) :
    ∃ c : Output G H L M X A μ N p k 1, ∃ R, Sockets.Painted σ S c.F R := by
  let t : ℕ := 2^l*2
  have hn' : 100 ≤ t := hn
  have hz' : z = 2*(2*(2*t)) := by change z = 8*t at hz; omega
  have hr' := (by decide : 6 ≤ Transfer.r0*12+1).trans hr
  choose f hf using fun j => (ht j).few.schedule hl
  have hb : Books G H L M X A μ N s T U (W ∪ ∅) F := by simpa using b
  rw [hz'] at hc
  have hf' (j) : Track (F j) (E j) (F j) W p z (f j) (2*(2*(2*t))) 0 :=
    by rw [← hz']; exact hf j
  obtain ⟨T1,U1,Z1,F1,P1,hP1,b1,hc1,hz1,hf1⟩ :=
    advance_first hb h hd hp hr' (i := 0) (n := 2*(2*t)) (by simpa using hz') (by omega) hc hf' (Recent.zero G)
      hP (fun j => (ht j).small) (by rw [← hz']; exact fun j => (ht j).space)
  obtain ⟨T2,U2,Z2,F2,P2,hP2,hR2,b2,hc2,hz2,hf2⟩ :=
    advance b1 h hd hp hr' (i := 1) (n := 2*t) (by simpa using hz') (by omega) hc1 (fun j => (hf1 j).1) hz1 hP1
      (fun j => (hf1 j).2)
  obtain ⟨T3,U3,Z3,F3,P3,hP3,hR3,b3,hc3,hz3,hf3⟩ :=
    advance b2 h hd hp hr' (i := 2) (n := t) (by norm_num; omega) (by omega) hc2 hf2 hz2 hP2 hR2
  exact descend b3 h hd hp hr hs hc3 hz3
    (fun j => (hf3 j).sub.trans (hf3 j).few.1)
    (fun j => (hf3 j).done) hP3 hR3
    (fun j => (hf3 j).degree)

def Procedure (D : ℕ) (ε K : ℝ) :=
  ∀ {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k : ℕ}
    {G H L M : SimpleGraph V} {X : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {η : ℝ} {σ : Spec V} {S : Bag V},
    D ≤ p → η ≤ ε → Input G H L M X A μ N d p k η a →
    (∀ v, H.degree v + (row σ S v).card ≤ 2*k) → Small σ S (η^4*p+100) →
    ∃ c : Output G H L M X A μ N p k K, ∃ R, Sockets.Painted σ S c.F R

def Splits := ∃ (D : ℕ) (ε K : ℝ), 0 < ε ∧ 1 ≤ K ∧ Procedure.{u} D ε K

theorem splits : Splits.{u} := by
  obtain ⟨z,l,hz,hn,hl,hz',hz''⟩ := separator_exists
  obtain ⟨d₀,hd₀⟩ := Transfer.eventually_large 6
  obtain ⟨d₁,hd₁⟩ := Transfer.eventually_large (Transfer.r0*12+1)
  obtain ⟨d₂,hd₂⟩ := Pool.eventually_large
  obtain ⟨d₃,hd₃⟩ := Scale.eventually_growth (40*(20*Transfer.r0+1000))
  obtain ⟨d₄,hd₄⟩ := exists_nat_gt (exp (100000*(z:ℝ)))
  have hzpos : 0 < (z:ℝ) := zero_lt_one.trans_le hz'
  refine ⟨max d₀ (max d₁ (max d₂ (max d₃ d₄))),1/(8192*z),1,by positivity,le_rfl,?_⟩
  intro V _ I _ d p k G H L M X A a μ N η σ S hD he h hrow hS
  have hp := hd₁ p (by omega)
  have hd := hd₀ d ((by omega : d₀ ≤ p).trans h.scale)
  have ht : 100000*(z:ℝ) ≤ log p := (Real.le_log_iff_exp_le hp.cover.pos).mpr
    (hd₄.le.trans (Nat.cast_le.mpr (by omega)))
  obtain ⟨J,inst,F,E,T,U,W,s,P,hP,hc,b,hf,hs⟩ := prepare h (hd₂ p (by omega)) hp (hd₃ p (by omega))
    (by unfold Transfer.r0; decide) hd hz' hz'' ht (by
      have hh : 1/(8192*(z:ℝ)) * 2 = 1/(4096*z) := by field_simp; ring
      linarith only [he,hh]) hrow hS
  exact three b h hd hp le_rfl hz hn hl hc hP hf hs


end LinearArboricity.Payment.Prime.Marked
