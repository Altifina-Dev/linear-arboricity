import LinearArboricity.Branch
import LinearArboricity.WaitingTags

/-! All coarse groups in the prescribed order, with the successive
receivers and the actual sets of edges in both children at each split.
The choice of categories may depend on the current blocked vertices. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Potential

universe u v
variable {V : Type u} [Fintype V] {C : Type v} [Fintype C]
    {G H : SimpleGraph V} {U X : Finset V} {o : V → V → Bool}
    {T E Y M : Finset (Sym2 V)} {c : V → V → C} {e : Sym2 V}
    {i j : Bool} {x y : V} {k d K : ℕ}

variable {b : Sym2 V → Bool} {α : ℝ} {f : Sym2 V → ℝ} {p : C}

variable {P : Finset (Sym2 V)} {B : Finset ↥P} {a : V → V → ℕ}
    {m : ℝ} {g l : ℕ} {cost : Bool → ℕ}

open Transfer Protect Signs Scale

variable {L N : SimpleGraph V} {J : Type*} [Fintype J] {μ : J → V → ℝ} {w : J → ℝ}
    {r : V → ℕ} {u : ℕ} {Z : Bool → Finset (Sym2 V)}

variable {ks : List ℕ} {s : ℕ} {cat : Finset V → V → V → C}

inductive Chain (G H : SimpleGraph V) (U : Finset V) (d : ℕ) (m : ℝ)
    (a : V → V → ℕ) (o : V → V → Bool) (cat : Finset V → V → V → C)
    (μ : J → V → ℝ) (w : J → ℝ) :
    SimpleGraph V → SimpleGraph V → Finset V → ℕ → ℕ → List ℕ → ℕ →
      Finset (Sym2 V) → Finset (Sym2 V) → Prop where
  | stop {L N X l k T E} (lo : 2 * Stage.minimum d ≤ k) (hi : k < 3 * Stage.minimum d)
      (h : Branch G H N U X d k l m a o T E) (hr : Transfer.Receiver G L N X) :
      Chain G H U d m a o cat μ w L N X l k [] k T E
  | step {L N X l k u ks s T E P B Y} (split : Stage.Split (Stage.minimum d) k u)
      (h : Branch G H N U X d k l m a o T E) (hr : Transfer.Receiver G L N X)
      (splitData : Division G H L N X U T E o a d k u l m (cat X) μ w P B Y)
      (group : Branch G H (remain N B) U (X ∪ Transfer.blocked N B) d u (l+1)
        m a o (Y true) (Y true ∩ E))
      (tail : Chain G H U d m a o cat μ w (enlarge L N B) (remain N B)
        (X ∪ Transfer.blocked N B) (l+1) (k-u) ks s (Y false) (Y false ∩ E)) :
      Chain G H U d m a o cat μ w L N X l k (u :: ks) s T E

theorem cost_floor (hp : Pool.Large d) (hk : Stage.minimum d ≤ k) :
    L2 d ^ 2 / 2 ≤ k := by
  apply le_trans _ (Waiting.min_cost hp hk)
  linarith only [pow_le_pow_right₀ hp.regular.one (show 2 ≤ 12 by decide),sq_nonneg (L2 d)]

theorem build_chain (hr : Ranks G H d a)
    (hd : Transfer.Large K d) (hw : LargeWalk d) (hp : Pool.Large d)
    (hm : 0 < m) (hs : Stage.Schedule (Stage.minimum d) k ks s)
    (hμ : Measures μ w K d) (cat : Finset V → V → V → C)
    (h : Branch G H N U X d k l m a o T E) (recvr : Transfer.Receiver G L N X)
    (hj : (l : ℝ) + ks.length ≤ 10*Real.log d) (hu : k ≤ d) :
    Chain G H U d m a o cat μ w L N X l k ks s T E := by
  induction hs generalizing L N X l T E with
  | stop lo hi => exact .stop lo hi h recvr
  | @step k u s ks split _ ih =>
    have hk := cost_floor hp (show Stage.minimum d ≤ k by have := split.start; omega)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one] at hj
    have hl : (l : ℝ) ≤ 10*Real.log d := by
      linarith only [hj,Nat.cast_nonneg (α := ℝ) ks.length]
    have ha := h.active hp hd hw hl hk hu
    obtain ⟨P,B,Y,div⟩ := divide hr hd hw hp hm split recvr ha hμ h.directed h.quota
      h.set h.kernel (cat X)
    have hh := h.step hr hp hd hw hl hk (le_sup_right.trans recvr.sub) split div
    refine .step split h recvr div (hh true) ?_
    apply ih (hh false) div.receiver _ (le_trans (Nat.sub_le _ _) hu)
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [hj]

theorem coarse_groups {A : Finset (Finset V)} (hg : G.IsRegularOfDegree d)
    (hi : Cover.Initial G A d L N X) (hh : H ≤ G \ (L ⊔ N))
    (h : Opening G L N H X U k d a r)
    (hd : Transfer.Large K d) (hw : LargeWalk d) (hp : Pool.Large d) (he : d = 2*k+1)
    (hm : 0 < m) (hm' : m ≤ L2 d ^ 2)
    (hs : Stage.Schedule (Stage.minimum d) k ks s)
    (hμ : Measures μ w K d) (cat : Finset V → V → V → C) :
    ∃ o, Chain G H U d m a o cat μ w L N X 0 k ks s
      (edgeList (G \ (L ⊔ N))) (kernelSet H U) := by
  obtain ⟨o,ho⟩ := first_branch hg hi hh h hd hp he hm hm'
  have hu : k ≤ d := by omega
  have hk : 0 < k := by
    have := (Stage.minimum_power d).pos
    have := hs.remainder.1
    have := hs.sum
    omega
  have hl := Real.log_le_log (Nat.cast_pos.mpr hk) (Nat.cast_le.mpr hu)
  exact ⟨o,build_chain h.ranks hd hw hp hm hs hμ cat ho h.receiver
    (by rw [Nat.cast_zero]; linarith only [hs.length,hl,hd.log]) hu⟩

end LinearArboricity.Splitting
