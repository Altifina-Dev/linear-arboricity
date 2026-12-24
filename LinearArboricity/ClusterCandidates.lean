import LinearArboricity.ClusterStepTwo
import Mathlib.Tactic.DeriveFintype

/-! The candidates retained at a deficient cluster after exchanges in Step 3. -/

open scoped Classical
open Finset

namespace LinearArboricity.Cluster

universe u

structure Candidate (V : Type u) (q : ℕ) where
  part : Pair V
  leaf : V
  center : V
  color : Fin q
  deriving Fintype

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {d q : ℕ} {θ γ ρ : ℝ}
  {S R : Finset (Pair V)} {D : Pair V → Finset V} {s : Pair V → ℕ}
  {M : Pair V → V → Finset V} {P : Pair V} {F : Fin q → SimpleGraph V} {r : Fin q}

/-- The data used in counting. Exchanges leave the receiver unchanged. -/
structure AfterExchanges (G : SimpleGraph V) (S : Finset (Pair V)) (d : ℕ) (θ γ : ℝ)
    (D : Pair V → Finset V) (s : Pair V → ℕ) (M : Pair V → V → Finset V)
    (R : Finset (Pair V)) (F : Fin q → SimpleGraph V) (r : Fin q) : Prop
    extends Plan G S d θ (threshold d γ) D s M R where
  partition : Partitions (exterior G S) F
  local_bound : ∀ P ∈ S, 0 < need G S d P → ∀ i,
    ((∑ x ∈ D P, (F i).degree x : ℕ) : ℝ) ≤ 10 * γ * threshold d γ (s P)
  candidates : ∀ P ∈ R, θ ^ 2 / 3000 * d * s P ≤
    ∑ w ∈ (free S).filter (fun x => (F r).degree x ≤ 1), (loadAt (D P) (M P) w : ℝ)

structure Remaining (G : SimpleGraph V) (S : Finset (Pair V)) (d : ℕ)
    (D : Pair V → Finset V) (M : Pair V → V → Finset V) (R : Finset (Pair V))
    (F : Fin q → SimpleGraph V) (r : Fin q) (e : Candidate V q) : Prop where
  active : e.part ∈ R
  deficient : oddCount F e.part.1 < need G S d e.part
  leaf : e.leaf ∈ D e.part
  edge : e.center ∈ M e.part e.leaf
  adj : (F e.color).Adj e.leaf e.center
  useful : e.color ≠ r
  even : ¬ Odd (cutSize (F e.color) e.part.1)
  available : (F r).degree e.center ≤ 1
  isolated : (F r).degree e.leaf = 0

noncomputable def remaining (G : SimpleGraph V) (S : Finset (Pair V)) (d : ℕ)
    (D : Pair V → Finset V) (M : Pair V → V → Finset V) (R : Finset (Pair V))
    (F : Fin q → SimpleGraph V) (r : Fin q) :=
  univ.filter (Remaining G S d D M R F r)

@[simp] lemma mem_remaining {e : Candidate V q} :
    e ∈ remaining G S d D M R F r ↔ Remaining G S d D M R F r e := by
  simp [remaining]

def Blocks (F : Fin q → SimpleGraph V) (e f : Candidate V q) : Prop :=
  e.part = f.part ∨ e.color = f.color ∨ Odd (cutSize (F f.color) e.part.1) ∨
    (F f.color).degree e.leaf ≠ 0

def Stuck (F : Fin q → SimpleGraph V) (T : Finset (Candidate V q)) : Prop :=
  ∀ e ∈ T, ∀ f ∈ T, e.center = f.center → Blocks F e f ∨ Blocks F f e

def Conflict (e f : Candidate V q) : Prop :=
  e.center = f.center ∨ e.part = f.part ∧ (e.color = f.color ∨ e.leaf = f.leaf)

variable {e f : Candidate V q}

lemma Remaining.center (he : Remaining G S d D M R F r e)
    (a : AfterExchanges G S d θ γ D s M R F r) : e.center ∈ free S :=
  (mem_inter.mp ((a.selected e.part he.active).edges _ he.leaf he.edge)).2

lemma Remaining.core (he : Remaining G S d D M R F r e)
    (a : AfterExchanges G S d θ γ D s M R F r) : e.leaf ∈ e.part.2 :=
  (a.blocks e.part (a.active e.part he.active).1 (a.active e.part he.active).2).subset he.leaf

lemma Remaining.part_mem (he : Remaining G S d D M R F r e)
    (a : AfterExchanges G S d θ γ D s M R F r) : e.part ∈ S :=
  (a.active e.part he.active).1

lemma Remaining.endpoint_unique (he : Remaining G S d D M R F r e)
    (hf : Remaining G S d D M R F r f) (a : AfterExchanges G S d θ γ D s M R F r)
    (hs : Selection G d θ (θ / 2) ρ S) (hx : e.leaf = f.leaf) (hw : e.center = f.center) :
    e = f := by
  have hp : e.part = f.part := by
    by_contra hn
    exact disjoint_left.mp (a.disjoint hs he.active hf.active hn) he.leaf (hx.symm ▸ hf.leaf)
  have hc : e.color = f.color := by
    have hu := (a.partition.2.2 e.leaf e.center).mp (a.partition.2.1 e.color he.adj)
    exact hu.unique he.adj (by rw [hx, hw]; exact hf.adj)
  cases e
  cases f
  simp_all only

lemma Scales.core_degree (h : Scales θ γ ρ d) (hs : Selection G d θ (θ / 2) ρ S)
    (hp : P ∈ S) {x : V} (hx : x ∈ P.2) : ((exterior G S).degree x : ℝ) ≤ γ ^ 2 * d := by
  have he : x ∉ free S := fun hw => mem_free.mp hw P hp ((hs.part P hp).subset hx)
  rw [exterior_degree _ he]
  have hsub : G.neighborFinset x ∩ free S ⊆ G.neighborFinset x \ P.1 := by
    intro w hw
    obtain ⟨ha, hm⟩ := mem_inter.mp hw
    exact mem_sdiff.mpr ⟨ha, mem_free.mp hm P hp⟩
  have hh : γ ^ 4 ≤ γ ^ 2 := pow_le_pow_of_le_one h.positive.le
    (by linarith only [h.small]) (by decide)
  refine le_trans (Nat.cast_le.mpr (card_le_card hsub)) (((hs.part P hp).external x hx).trans ?_)
  exact mul_le_mul_of_nonneg_right (by linarith only [hh, h.cuts, Real.sqrt_nonneg ρ])
    (Nat.cast_nonneg d)

end LinearArboricity.Cluster
