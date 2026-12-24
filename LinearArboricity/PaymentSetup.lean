import LinearArboricity.FullLimited

/-! Fixed stage data and the evolving state. The original, coarse and
current receivers are distinct because future bounds refer to all three. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V]

structure Setup (V : Type u) [Fintype V] where
  G : SimpleGraph V
  A : Finset (Finset V)
  d : ℕ
  q : ℕ
  θ : ℝ
  ρ : ℝ
  L₀ : SimpleGraph V
  M₀ : SimpleGraph V
  X₀ : Finset V
  H : SimpleGraph V
  P : Finset (SimpleGraph V)
  S : Finset V
  a : V → V → ℕ
  rank : V → ℕ
  o : V → V → Bool
  ks : List ℕ
  n : ℕ
  L₁ : SimpleGraph V
  M₁ : SimpleGraph V
  X₁ : Finset V
  R : Finset (Sym2 V)
  E : Fin ks.length → Finset (Sym2 V)
  Q : Fin ks.length → SimpleGraph V → SimpleGraph V
  last : Fin ks.length
  w : ℝ
  C : ℝ
  identity : d = 2*q+1
  ambient : SimpleGraph V
  sub : G ≤ ambient
  regular : ambient.IsRegularOfDegree d
  original : Cover.Initial ambient A d L₀ M₀ X₀
  exterior : ExteriorFamily A d
  initial : Cover.Initial G A d L₀ M₀ X₀
  prepared : Body.Prepared G L₀ M₀ H P d ρ θ
  opening : Splitting.Opening G L₀ M₀ H X₀ S q d a rank
  schedule : Stage.Schedule (Stage.minimum d) q ks n
  ready : ReadyGroups G L₀ M₀ H A P S X₀ q d ks n a rank o L₁ M₁ X₁ R E
  pools : Pool.Pools P d X₁ (Pool.time (tau d) n ks) last Q
  last_index : last.val + 1 = ks.length
  scales : Scales d w (10*C)
  low : 1 ≤ C
  high : C ≤ L2 d
  large : Pool.Large d
  transfer : Transfer.Large 8 d
  sampling : Sampling.Large θ d

namespace Setup

variable (b : Setup V)

abbrev BodyID := ↥b.P
abbrev Time := Fin b.ks.length
abbrev Ink (i : b.Time) := Fin (b.ks.get i)
abbrev Family := b.BodyID → SimpleGraph V
abbrev Batch (i : b.Time) := b.Ink i → SimpleGraph V
abbrev Tasks (i : b.Time) := b.BodyID → Task V (b.ks.get i)

noncomputable def tags (j : b.BodyID) (i : b.Time) (v : V) :=
  (portion j.val (b.E i)).degree v

noncomputable def reserve (j : b.BodyID) (v : V) := (portion j.val b.R).degree v

def real (i : b.Time) := portion b.H (b.E i)
def remainder := portion b.H b.R

noncomputable def quota (i : b.Time) := (Waiting.budget b.n b.ks i : ℝ)
noncomputable def time (i : b.Time) := Pool.time (tau b.d) b.n b.ks i

lemma degree (v : V) : b.G.degree v ≤ b.d :=
  (degree_le_of_le b.sub).trans (b.regular v).le

lemma groups : Groups b.H b.S b.X₁ b.d b.n b.R b.E :=
  Payment.ambient_groups b.ready b.prepared b.large b.transfer b.sub b.regular b.original b.identity b.schedule

lemma length : (b.ks.length : ℝ) ≤ 4 * log b.d := by
  have he := b.identity
  have hh := b.transfer.cover.degree
  exact b.schedule.length.trans (mul_le_mul_of_nonneg_left (Real.log_le_log
    (by exact_mod_cast (show 0 < b.q by omega))
    (by exact_mod_cast (show b.q ≤ b.d by omega))) (by norm_num))

lemma protect : Protect.Measures (tests b.A b.P b.H b.S b.R b.E)
    (sizes b.A b.P b.H b.S b.R b.E b.d b.n) 5 b.d :=
  b.groups.protect b.large b.schedule b.identity
    (Protect.protect_all b.sampling b.exterior b.prepared.bundle.family b.prepared.bounded)

end Setup

structure Position (b : Setup V) (i : ℕ) where
  L : SimpleGraph V
  M : SimpleGraph V
  X : Finset V
  D : b.Family
  F : Colors V b.ks
  t : ℕ
  time : (t:ℝ) ≤ i * (10*b.C * log b.d)
  receiver : Transfer.Receiver b.G L M X
  grows : b.L₁ ⊔ b.M₁ ≤ L ⊔ M
  history : History b.d b.w (10*b.C) (tests b.A b.P b.H b.S b.R b.E)
    (sizes b.A b.P b.H b.S b.R b.E b.d b.n) b.X₁ X i t
  ledger : Ledger b.G (L ⊔ M) b.remainder b.real D F i
  state : ∀ j, Waiting.State j.val (fun a => b.Q a j.val) (b.tags j) (b.reserve j) i (D j)

namespace Position

variable {b : Setup V} {i : ℕ}

noncomputable def initial (b : Setup V) : Position b 0 where
  L := b.L₁
  M := b.M₁
  X := b.X₁
  D := fun j => j.val
  F := fun _ _ => ⊥
  t := 0
  time := by simp
  receiver := b.ready.receiver
  grows := le_rfl
  history := History.init _ _ _ _ _ _
  ledger := initial_ledger b.ready b.prepared
  state := fun j => Waiting.init b.pools j.property (b.ready.tagged _ j.property)

variable (s : Position b i)

lemma limits (hi : i ≤ b.ks.length) : Limits b.d b.w (10*b.C) (40*b.C) i s.t := by
  have hh : (i:ℝ) ≤ 4 * log b.d := (Nat.cast_le.mpr hi).trans b.length
  have hp := b.scales.pos
  have hl := b.transfer.pos
  refine ⟨b.scales,hh,s.time.trans ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right hh (mul_nonneg hp.le hl.le)).trans_eq (by ring)
  · linarith only [b.scales.log_bound,b.low]

theorem preserved (hi : i ≤ b.ks.length) :
    Cycles.Preserved b.L₀ b.M₀ (s.L ⊔ s.M) b.X₀ s.X b.A :=
  s.history.kept (s.limits hi) b.ready b.transfer b.identity b.schedule b.initial
    s.receiver s.grows

theorem blocked (hi : i ≤ b.ks.length) (j : b.BodyID) :
    (∑ v ∈ s.X, (b.reserve j v:ℝ)) ≤ iota b.w * b.n * weight b.d j.val ∧
      ∀ a, ∑ v ∈ s.X, (b.tags j a v:ℝ) ≤ iota b.w * b.ks.get a * weight b.d j.val :=
  s.history.ambient_tags (s.limits hi) b.ready b.transfer b.large b.sub b.regular b.original
    b.prepared b.schedule j.property

theorem neighbors (hi : i ≤ b.ks.length) (j : Label b.ks) (v : V) :
    (degIn (group b.H b.R b.E j) s.X v : ℝ) ≤ iota b.w * cost b.ks b.n j / sep b.w i ∧
    (degIn (group b.H b.R b.E j) s.X v : ℝ) ≤ iota b.w * cost b.ks b.n j ∧
    (degIn (core b.H b.S b.R b.E j) s.X v : ℝ) ≤
      iota b.w * (core b.H b.S b.R b.E j).degree v :=
  b.groups.neighbors (s.limits hi) s.history j v

end Position
end LinearArboricity.Payment
