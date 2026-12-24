import LinearArboricity.PaymentSetup

/-! Adding arbitrary large vertex sets to the permanent tests at the
start of a stage. The split protects them through its transfer rounds. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V]
variable {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {J : SimpleGraph V} {v u : V}

structure Watch (d r : ℕ) (A : Finset (Finset V)) : Prop where
  size : ∀ X ∈ A, log d ^ 12 ≤ (X.card:ℝ)
  overlap : ∀ v, (A.filter fun X => v ∈ X).card ≤ d ^ r

lemma Watch.measures {r : ℕ} (h : Watch b.d r A) :
    Protect.Measures (Protect.exterior A) (Protect.exteriorSize A) r b.d := by
  refine ⟨?_,?_,fun a => h.size _ a.property,?_⟩
  · intro j v
    unfold Protect.exterior Protect.indicator
    split <;> norm_num
  · intro j
    unfold Protect.exterior Protect.exteriorSize
    rw [Protect.indicator_sum,inter_univ]
  · intro v
    refine le_trans ?_ (h.overlap v)
    refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ he => Subtype.ext he)
    intro j hj
    have hh := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨j.property,by by_contra hn; simp [Protect.exterior,Protect.indicator,hn] at hh⟩

namespace Setup

variable (b : Setup V)

noncomputable def measure (A : Finset (Finset V)) :=
  Sum.elim (tests b.A b.P b.H b.S b.R b.E) (Protect.exterior A)

noncomputable def amount (A : Finset (Finset V)) :=
  Sum.elim (sizes b.A b.P b.H b.S b.R b.E b.d b.n) (Protect.exteriorSize A)

lemma measures (h : Watch b.d 5 A) :
    Protect.Measures (b.measure A) (b.amount A) 6 b.d :=
  b.protect.combine h.measures (by exact_mod_cast b.transfer.two)

end Setup

structure ColorsAt (b : Setup V) (i : b.Time) (s : Position b i.val)
    (A : Finset (Finset V)) where
  L : SimpleGraph V
  M : SimpleGraph V
  X : Finset V
  t : ℕ
  F : b.Batch i
  T : b.Tasks i
  split : Split b.G (b.real i) s.L s.M s.X (b.measure A) (b.amount A)
    (fun j => b.tags j i) (b.ks.get i) b.d (b.quota i) (b.time i)
    (sep b.w i.val) b.C (iota b.w) L M X t F T
  source : Matches (i := i) b.P b.Q s.D T

namespace ColorsAt
variable (c : ColorsAt b i s A)
include c

lemma frame : Frame b.d b.n b.q (sep b.w i.val) b.C (iota b.w)
    (b.G \ (b.L₀ ⊔ b.M₀)) b.X₁ c.X b.P b.ks i b.last b.Q s.D b.tags b.reserve c.T :=
  ⟨b.large,b.schedule,b.identity,b.prepared.bundle.family,b.prepared.bounded,b.pools,
    fun j => b.ready.tagged _ j.property, s.state,c.source.body,c.source.left,
    c.source.union,c.source.disjoint,c.source.free_edges,c.source.reserve,
    c.split.tags,c.split.tests⟩

lemma account (e : Sym2 V) :
    count (s.L ⊔ s.M) e + count (b.real i) e =
      count (c.L ⊔ c.M) e + ∑ j, count (c.F j) e := c.split.account e

lemma fresh (j : b.BodyID) (x y : V) (he : (s.D j).Adj x y) : ¬c.M.Adj x y :=
  fun hh => s.ledger.clear c.account j _ _ he (Or.inr hh)

lemma time : ((s.t + c.t : ℕ) : ℝ) ≤ ((i.val+1:ℕ):ℝ) * (10*b.C * log b.d) := by
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact add_le_add s.time c.split.rounds

lemma trace {Z : Finset V}
    (h : History b.d b.w (10*b.C) (b.measure A) (b.amount A) Z s.X i.val s.t) :
    History b.d b.w (10*b.C) (b.measure A) (b.amount A) Z c.X i.val (s.t+c.t) :=
  c.split.trace h

lemma basic : History b.d b.w (10*b.C) (tests b.A b.P b.H b.S b.R b.E)
    (sizes b.A b.P b.H b.S b.R b.E b.d b.n) b.X₁ c.X i.val (s.t + c.t) := by
  refine ⟨s.history.old.trans c.split.grows,fun a => ?_⟩
  have he : c.X \ b.X₁ = (s.X \ b.X₁) ∪ (c.X \ s.X) := by
    ext v
    have hh : v ∈ s.X → v ∈ c.X := fun hv => c.split.grows hv
    have hh' : v ∈ b.X₁ → v ∈ s.X := fun hv => s.history.old hv
    simp only [mem_sdiff,mem_union]
    tauto
  have hd : Disjoint (s.X \ b.X₁) (c.X \ s.X) :=
    disjoint_left.mpr fun _ hv hu => (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).1
  rw [he,sum_union hd]
  refine (add_le_add (s.history.cost a) (c.split.measure (Sum.inl a))).trans_eq ?_
  unfold used Setup.amount
  simp only [Sum.elim_inl, Nat.cast_add]
  ring

end ColorsAt
end LinearArboricity.Payment
