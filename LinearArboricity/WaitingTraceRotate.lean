import LinearArboricity.WaitingTraceFirst

/-! Rotate a based cycle so that an occurrence of any prescribed
fragment becomes its first edge. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Trace

variable {V F : Type*} {G : SimpleGraph V} {P Q : Sequence G}
    {B : Board G F} {n i j r : ℕ}

def shift (n r i : ℕ) := if r+i < n then r+i else r+i-n

lemma shift_lt (hr : r < n) (hi : i ≤ n) : shift n r i < n := by
  unfold shift
  split <;> omega

lemma shift_next (hr : r < n) (hi : i < n) :
    shift n r (i+1) = shift n r i+1 ∨
    (shift n r i+1 = n ∧ shift n r (i+1) = 0) := by
  unfold shift
  split <;> split <;> omega

def rotated (P : Sequence G) (r : ℕ) (hr : r < P.len) (hc : P.atV P.len = P.atV 0) :
    Sequence G where
  len := P.len
  atV := fun i => P.atV (shift P.len r i)
  adj := by
    intro i hi
    have hh := P.adj _ (shift_lt hr hi.le)
    rcases shift_next hr hi with he|⟨he,h⟩
    · rwa [he]
    · rwa [he,hc,← h] at hh
  simple := by
    intro i j hi hi' hj he
    have hu := shift_lt hr hi'.le
    have hv := shift_lt hr hj
    have hh : shift P.len r i = shift P.len r j := by
      by_cases h : 0 < shift P.len r i
      · exact P.simple _ _ h hu hv.le he
      by_cases h' : 0 < shift P.len r j
      · exact (P.simple _ _ h' hv hu.le he.symm).symm
      omega
    unfold shift at hh
    split at hh <;> split at hh <;> omega

lemma rotated_closed (hr : r < P.len) (hc : P.atV P.len = P.atV 0) :
    (rotated P r hr hc).atV P.len = (rotated P r hr hc).atV 0 := by
  change P.atV (shift P.len r P.len) = P.atV (shift P.len r 0)
  rw [show shift P.len r P.len = r by unfold shift; split <;> omega,
      show shift P.len r 0 = r by unfold shift; split <;> omega]

lemma rotated_edge (hr : r < P.len) (hc : P.atV P.len = P.atV 0) (hi : i < P.len) :
    (rotated P r hr hc).edge i = P.edge (shift P.len r i) := by
  change s(P.atV (shift P.len r i),P.atV (shift P.len r (i+1))) =
    s(P.atV (shift P.len r i),P.atV (shift P.len r i+1))
  rcases shift_next hr hi with he|⟨he,h⟩
  · rw [he]
  · rw [h,he,hc]

lemma rotated_runs {x : F → Bool} {c : Bool} (hr : r < P.len) (hc : P.atV P.len = P.atV 0)
    (hx : B.runs x c P P.len) :
    B.runs x c (rotated P r hr hc) P.len := by
  intro i hi
  rw [Board.label,rotated_edge hr hc hi]
  exact hx _ (shift_lt hr hi.le)

lemma rotated_inj (hr : r < P.len) (hs : r < Q.len)
    (hc : P.atV P.len = P.atV 0) (hd : Q.atV Q.len = Q.atV 0)
    (hn : P.len = Q.len) (he : ∀ i, i ≤ P.len →
      (rotated P r hr hc).atV i = (rotated Q r hs hd).atV i) :
    ∀ i, i ≤ P.len → P.atV i = Q.atV i := by
  have hh (i) (hi : i < P.len) : P.atV i = Q.atV i := by
    let j := if r ≤ i then i-r else P.len+i-r
    have hj : j ≤ P.len := by unfold j; split <;> omega
    have hk : shift P.len r j = i := by
      unfold shift j
      split <;> split <;> omega
    have hu : P.atV (shift P.len r j) = Q.atV (shift Q.len r j) := he j hj
    rwa [← hn,hk] at hu
  intro i hi
  rcases hi.eq_or_lt with h|h
  · rw [h,hc,hn,hd]
    exact hh 0 (by omega)
  · exact hh _ h

end LinearArboricity.Terminal.Trace
