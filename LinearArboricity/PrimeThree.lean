import LinearArboricity.PrimeBelow

/-! All conflicts have been resolved at one eighth of the separation cost. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Separation Terminal

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m n z : ℕ}
    {G H L M T U : SimpleGraph V} {X Y W Z : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η s : ℝ} {i : Fin 3}
    {J : Type u} [Fintype J] {F D E : J → SimpleGraph V} {f : J → V → Fin 3}

theorem Books.three (b : Books G H L M X A μ N s T U W F)
    (h : Input G H L M X A μ N d p k η a)
    (hd : Transfer.Large 6 d) (hp : Transfer.Large r p) (hr : Transfer.r0*12+1 ≤ r)
    (hz : z = 8*(2^l*2)) (hn : 100 ≤ 2^l*2) (hl : 20000 ≤ log z)
    (hc : Fintype.card J * z = k)
    (ht : ∀ j, Few (F j) (E j) W p z)
    (hs : s + 2/log p^3 + 2/log p^3 + 2/log p^3 + 2/log p^3 ≤ 1/log p) :
    Nonempty (Output G H L M X A μ N p k 1) := by
  let t : ℕ := 2^l*2
  have hn' : 100 ≤ t := hn
  have hz' : z = 2*(2*(2*t)) := by change z = 8*t at hz; omega
  have hr' := (by decide : 6 ≤ Transfer.r0*12+1).trans hr
  choose f hf using fun j => (ht j).schedule hl
  have hb : Books G H L M X A μ N s T U (W ∪ ∅) F := by simpa using b
  rw [hz'] at hc
  have hf' (j) : Track (F j) (E j) (F j) W p z (f j) (2*(2*(2*t))) 0 :=
    by rw [← hz']; exact hf j
  obtain ⟨T1,U1,Z1,F1,b1,hc1,hz1,hf1⟩ :=
    hb.advance h hd hp hr' (i := 0) (n := 2*(2*t)) (by simpa using hz') (by omega) hc hf' (Recent.zero G)
  obtain ⟨T2,U2,Z2,F2,b2,hc2,hz2,hf2⟩ :=
    b1.advance h hd hp hr' (i := 1) (n := 2*t) (by simpa using hz') (by omega) hc1 hf1 hz1
  obtain ⟨T3,U3,Z3,F3,b3,hc3,hz3,hf3⟩ :=
    b2.advance h hd hp hr' (i := 2) (n := t) (by norm_num; omega) (by omega) hc2 hf2 hz2
  exact b3.descend h hd hp hr hs hc3 hz3
    (fun j => (hf3 j).sub.trans (hf3 j).few.1)
    (fun j => (hf3 j).done)
    (fun j => (hf3 j).degree)

end LinearArboricity.Payment.Prime
