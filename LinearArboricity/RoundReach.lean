import LinearArboricity.RoundThree

/-! The three rounds are run once per stage. The input of a
later split includes a girth bound, the clean-window witness,
and the full accounts, including defects. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

open Separation

variable {m z : ℕ} {Z : Finset V}


namespace RoundBoard

open LinearArboricity.Terminal.Directions LinearArboricity.Terminal.Links

theorem reach {c : ℕ} (h : Course b i s A D n)
    {p : Board b i s A D n c r y I U}
    (a : Sharp p) {F : I → SimpleGraph V} (hm : Middle p F 1)
    (hn : n = ⌊L2 b.d^25⌋₊)
    (hc : c = Payment.sep b.w i.val) (he : 2^r*c = b.ks.get i)
    (hs : Payment.sep b.w i.val = 2*(2*(2*k))) :
    ∃ (q : RoundBoard b i s A D n k (r+3) (y+3) 3 (((I × Bool) × Bool) × Bool) U),
      q.Clean ∧ (∀ j, Girth (q.graph j) (blockSize b.d 1000)) ∧ 2^(r+3)*k = b.ks.get i := by
  have hh : c = 2*(2*(2*k)) := hc.trans hs
  clear hc
  subst c
  obtain ⟨f,hf⟩ := start a hm hs.symm (hs ▸ large_sep b i)
  exact three h hf hn he hs

end RoundBoard

end LinearArboricity.Channel
