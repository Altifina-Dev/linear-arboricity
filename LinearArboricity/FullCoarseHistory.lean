import LinearArboricity.FullCoarseDivision
import LinearArboricity.FullSocketSeries
import LinearArboricity.HistoryStart

/-! The two errors of less than one sum geometrically along a
branch. Eight extra positions suffice at every stage. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Sockets
open Balance Potential Splitting Payment.Prime.Marked

universe u v
variable {V : Type u} [Fintype V] {C : Type v} [Fintype C]
    {G H : SimpleGraph V} {U X : Finset V} {o : V → V → Bool}
    {T E Y M : Finset (Sym2 V)} {c : V → V → C} {e : Sym2 V}
    {i j : Bool} {x y : V} {k d K : ℕ}

variable {b : Sym2 V → Bool} {α : ℝ} {f : Sym2 V → ℝ} {p : C}

variable {σ : Spec V} {S : Bag V} {z u₀ : Dir V}

variable {P : Finset (Sym2 V)} {B : Finset ↥P} {a : V → V → ℕ}
    {m : ℝ} {g l : ℕ} {cost : Bool → ℕ}

open Transfer Protect Signs Scale

variable {L N : SimpleGraph V} {J : Type*} [Fintype J] {μ : J → V → ℝ} {w : J → ℝ}
    {r : V → ℕ} {u : ℕ}


variable {ks : List ℕ} {s : ℕ} {cat : Finset V → V → V → C} {δ : ℝ}

def Ready (σ : Spec V) (u₀ : Dir V) (o : V → V → Bool)
    (δ : ℝ) (k : ℕ) (T S : Bag V) :=
  Seats σ S u₀ T o k ∧ Small σ S (δ * k + 8)

omit [Fintype V] in
theorem Small.weaken {a b : ℝ} (h : Small σ S a) (hab : a ≤ b) : Small σ S b :=
  ⟨fun v => (h.site v).trans hab,fun c => (h.cls c).trans hab⟩

omit [Fintype V] in
theorem coarse_bound (hs : Stage.Split (Stage.minimum d) k u)
    (h : Small σ S (δ * k + 8)) (he : Evenly σ S u₀ ((u : ℝ)/k) z) (j : Bool) :
    Small σ (piece S z j) (δ * (costs k u j) + 8) := by
  obtain ⟨_,hl,hu,hc⟩ := cost_share hs
  have hh : share ((u : ℝ)/k) j ≤ 3/4 := by
    cases j
    · change 1 - (u : ℝ)/k ≤ 3/4
      linarith only [hl]
    · exact hu
  apply (he.small h ⟨by linarith only [hl],by linarith only [hu]⟩ j).weaken
  rw [hc]
  linarith only [hh]

theorem coarse (hr : Ranks G H d a)
    (hd : Transfer.Large K d) (hw : LargeWalk d) (hp : Pool.Large d)
    (hm : 0 < m) (hs : Stage.Schedule (Stage.minimum d) k ks s)
    (hμ : Measures μ w K d) (cat : Finset V → V → V → C)
    (h : Branch G H N U X d k l m a o T E) (recvr : Transfer.Receiver G L N X)
    (hj : (l : ℝ) + ks.length ≤ 10*Real.log d) (hu : k ≤ d)
    (ready : Ready σ u₀ o δ k T S) :
    ∃ L' N' X' R F S' W, Splitting.History G H U d m a o cat μ w
      L N X l k ks s T E L' N' X' R F ∧ Series S S' W ∧
        Ready σ u₀ o δ s R S' ∧ ∀ i, Ready σ u₀ o δ (ks.get i) (F i) (W i) := by
  induction hs generalizing L N X l T E S with
  | stop lo hi =>
    exact ⟨_,_,_,_,_,_,_,.stop lo hi h recvr,Series.done _,ready,fun i => Fin.elim0 i⟩
  | @step k u s ks split _ ih =>
    have hk := cost_floor hp (show Stage.minimum d ≤ k by have := split.start; omega)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one] at hj
    have hl : (l : ℝ) ≤ 10*Real.log d := by
      linarith only [hj,Nat.cast_nonneg (α := ℝ) ks.length]
    have ha := h.active hp hd hw hl hk hu
    obtain ⟨P,B,Y,z,div,hz,hY⟩ := Sockets.divide hr hd hw hp hm split recvr ha hμ
      h.directed ready.1 h.set h.kernel (cat X)
    have hh := h.step hr hp hd hw hl hk (le_sup_right.trans recvr.sub) split div
    have hc (j) : Ready σ u₀ o δ (costs k u j) (Y j) (piece S z j) :=
      ⟨hY j,coarse_bound split ready.2 hz j⟩
    have ht : ((l+1:ℕ) : ℝ) + ks.length ≤ 10*Real.log d := by
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [hj]
    obtain ⟨L',N',X',R,F,S',W,hist,ser,rst,groups⟩ :=
      ih (hh false) div.receiver ht (le_trans (Nat.sub_le _ _) hu) (hc false)
    refine ⟨L',N',X',R,_,S',_,.step split h recvr div.record (hh true) hist,ser.add,rst,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero,List.get_cons_zero] using
        (show Ready σ u₀ o δ u (Y true) (piece S z true) from hc true)
    | succ i => simpa only [Fin.cons_succ,List.get_cons_succ] using groups i

end LinearArboricity.Sockets
