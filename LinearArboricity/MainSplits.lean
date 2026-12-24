import LinearArboricity.TwoSplits
import LinearArboricity.PrimeFinal
import LinearArboricity.PaymentEndOpening
import LinearArboricity.SharpMiddle

/-! The primed splitting input is now discharged. -/

namespace LinearArboricity

universe u

theorem large_degree_of_main_splits (main : Payment.MainSplits.{u}) :
    RegularEquality.{u} ∧ LargeMaximumDegree.{u} :=
  large_degree_of_splits main Payment.Prime.splits

open Finset SimpleGraph Real Payment Scale Splitting

theorem Channel.to_separation {V : Type u} [Fintype V] {b : Setup V} {i : b.Time}
    (s : Position b i.val) {A : Finset (Finset V)} (ha : Watch b.d 5 A)
    (hw : LargeWalk b.d) :
    let n := ⌊L2 b.d^25⌋₊
    ∃ (D : b.Tasks i) (r y : ℕ) (I U : Type u) (_ : Fintype I) (_ : Fintype U)
      (p : Channel.Board b i s A D n (Payment.sep b.w i.val) r y I U) (F : I → SimpleGraph V),
      Channel.Course b i s A D n ∧ Channel.Sharp p ∧ Channel.Middle p F 1 ∧
      2^r*Payment.sep b.w i.val = b.ks.get i ∧ y ≤ r := by
  obtain ⟨D,c⟩ := Channel.first_course s ha (Nat.floor_le (pow_nonneg b.large.regular.pos.le 25)) hw
  obtain ⟨I,U,fi,fu,p,hp,h⟩ := Channel.initial_board_sharp c
  obtain ⟨r,y,J,fj,z,F,hz⟩ := Channel.Sharp.reach c (p := p) h hp
  exact ⟨D,r,y,J,U,fj,fu,z,F,c,hz⟩

end LinearArboricity
