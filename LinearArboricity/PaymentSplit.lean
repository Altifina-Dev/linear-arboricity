import LinearArboricity.PaymentGroups
import LinearArboricity.CutTransferPayments
import LinearArboricity.WaitingFreeTerminal

/-! Interface between the splits of §9 and the payments. Counts here
refer to the original graph, including both copies of a vacant end at
an isolated vertex. The split may transfer a real edge to the receiver. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V] {d q r n t i : ℕ} {w K D θ ρ : ℝ} {M G J H L M₀ : SimpleGraph V}
    {X Y S Z : Finset V} {U : Finset (Finset V)} {P : Finset (SimpleGraph V)} {ks : List ℕ}
    {L' M' : SimpleGraph V} {a : V → V → ℕ} {rank : V → ℕ} {o : V → V → Bool}
    {R : Finset (Sym2 V)} {E : Fin ks.length → Finset (Sym2 V)}

variable {I : Type*} [Fintype I] {k : ℕ} {A : Type*} [Fintype A]

noncomputable def window (d : ℕ) := ⌈L2 d ^ 500⌉₊

def Task.Cuts (T : Task V k) (d : ℕ) (t : ℝ) :=
  ∀ c A B, (A = T.A ∧ B = T.B) ∨ (A = T.B ∧ B = T.A) →
    Cut.Draw.Branch (Cut.array T.Q A B (share d T.J) t)
      (L3 d ^ 9) t (Cut.testRange T.J d t) (fun v => share d T.J v)
      (fun v => ((T.tag c v : ℝ)/2)) (4 / Stage.minimum d)

structure Split (G J L M : SimpleGraph V) (X : Finset V)
    (μ : A → V → ℝ) (N : A → ℝ) (m : I → V → ℕ) (k d : ℕ)
    (q t s C ι : ℝ) (L' M' : SimpleGraph V) (Y : Finset V) (r : ℕ)
    (F : Fin k → SimpleGraph V) (T : I → Task V k) : Prop where
  receiver : Transfer.Receiver G L' M' Y
  extends_receiver : L ⊔ M ≤ L' ⊔ M'
  grows : X ⊆ Y
  rounds : (r:ℝ) ≤ 10 * C * log d
  measure : ∀ a, ∑ v ∈ Y \ X, μ a v ≤ r * (2 / log d ^ 3) * N a
  account : ∀ e : Sym2 V, tick (e ∈ (L ⊔ M).edgeSet) + tick (e ∈ J.edgeSet) =
    tick (e ∈ (L' ⊔ M').edgeSet) + ∑ c, tick (e ∈ (F c).edgeSet)
  capacity : ∀ c v, (F c).degree v + ∑ j, (T j).tag c v ≤ 2
  tags : ∀ j v, ∑ c, (T j).tag c v = m j v
  tests : ∀ j, (T j).Tested d q t s C ι Y
  cuts : ∀ j, (T j).Cuts d t
  girth : ∀ c, Terminal.Directions.Girth (F c) (Terminal.Free.target d)
  windows : ∀ c, Terminal.Sequence.Windows (F c)
    (Terminal.Sequence.survives G.edgeFinset Y) (window d) 10

structure Matches {i : Fin ks.length} (P : Finset (SimpleGraph V))
    (Q : Fin ks.length → SimpleGraph V → SimpleGraph V)
    (D : ↥P → SimpleGraph V) (T : ↥P → Task V (ks.get i)) : Prop where
  body : ∀ j, (T j).J = j.val
  left : ∀ j, Sides j.val (T j).A
  union : ∀ j, (T j).A ∪ (T j).B = verts j.val
  disjoint : ∀ j, Disjoint (T j).A (T j).B
  free_edges : ∀ j, (T j).R = Waiting.free (D j) (fun a => Q a j.val) i
  reserve : ∀ j, (T j).Q = Q i j.val

namespace Split

variable {μ : A → V → ℝ} {N : A → ℝ} {F : Fin k → SimpleGraph V} {T : I → Task V k}
    {m : I → V → ℕ} {u z s C ι : ℝ}
    (h : Split G J L M X μ N m k d u z s C ι L' M' Y r F T)
include h
omit [Fintype A]

lemma degree (c : Fin k) (v : V) : (F c).degree v ≤ 2 :=
  (Nat.le_add_right _ _).trans (h.capacity c v)

lemma trace (ht : History d w K μ N Z X i t) :
    History d w K μ N Z Y i (t+r) := by
  refine ⟨ht.old.trans h.grows,fun a => ?_⟩
  have he : Y \ Z = (X \ Z) ∪ (Y \ X) := by
    ext v
    have hh : v ∈ X → v ∈ Y := fun hv => h.grows hv
    have hh' : v ∈ Z → v ∈ X := fun hv => ht.old hv
    simp only [mem_sdiff,mem_union]
    tauto
  have hd : Disjoint (X \ Z) (Y \ X) :=
    disjoint_left.mpr fun _ hv hu => (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).1
  rw [he,sum_union hd]
  refine (add_le_add (ht.cost a) (h.measure a)).trans_eq ?_
  unfold used
  rw [Nat.cast_add]
  ring

end Split
end LinearArboricity.Payment
