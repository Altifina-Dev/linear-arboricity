import LinearArboricity.PrimeFlatRead
import LinearArboricity.PrimeFlatSpace
import LinearArboricity.PrimeFlatRecords
import LinearArboricity.WaitingHalveAccounts

/-! A whole level of unprescribed splits. Each expander has a hub
on every sheet. Only marked visits contribute to its expense. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {k d c r n : ℕ}
    {D : J → Task V k} {q t : ℝ} {M : J → V → ℕ}

open Terminal.Project

namespace Flat

variable {X : Finset V} {a e : ℝ} {m : ℕ}

theorem advance (hs : Subjects D d q t) (s : Source D M d)
    (p : Record D M d n q t l (2*c:ℕ) r X (Channel.toll d a r))
    (h : Turn.Capacity l H (2*c)) (u : Turn.Expenses D (Turn.skew l) d r m e)
    (hr : (r:ℝ) ≤ L2 d ^ 2) (hn : (n : ℝ) ≤ L2 d^25)
    (hc : 2 ∣ c) (hk : Fintype.card I * (2*c) = k) :
    ∃ (w : U → Bool) (F : I → Bool → SimpleGraph V),
      (∀ i v y, (H i).Adj v y ↔ ∃! b, (F i b).Adj v y) ∧ (∀ i b, F i b ≤ H i) ∧
      Turn.Capacity (l.branch w) (nextGraph F) c ∧
      Turn.Expenses D (Turn.skew (l.branch w)) d (r+1) m e ∧
      Record D M d n q t (l.branch w) c (r+1) X (Channel.toll d a (r+1)) := by
  have hd := Nat.cast_pos.mp hs.large.regular.dpos
  have hp : 0 < k := Nat.cast_pos.mp ((pow_pos hs.large.pos _).trans_le
    ((Stage.minimum_bound d).trans (Nat.cast_le.mpr hs.minimum)))
  obtain ⟨R,inst,inh,name,bit,hl,ha,hy⟩ :=
    halve_limited (within h) (by omega) hd l.distinct l.position
      (l.room h p.book).fits hk hp
  obtain ⟨x,hx⟩ := flat_choose hs p.book s hr hn h hl ha bit X
  obtain ⟨hu,F,hF,hF',hf⟩ := hy x
  have ht := room (l := l) (F := F) (w := readBit name bit x) hf
  have hw := p.book.positive
  have hc' : 1 ≤ 2*c := by exact_mod_cast hw
  exact ⟨_,F,hF,hF',ht,u.halve hu (flat_fee l hk hc' hs p.book s hr),
    Turn.Checks.advance p hs s hx ht (Subset.refl _) (Turn.flat_safe hs l _ X)⟩

end Flat
end LinearArboricity.Channel
