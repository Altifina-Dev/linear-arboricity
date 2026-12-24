import LinearArboricity.PaymentSubjects
import LinearArboricity.PaymentDivision

/-! The neighborhood measures of §9 at their stated allowances. A zero
neighborhood can be retained as a zero test with a positive allowance. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Setup
open Body Scale Waiting Protect

universe u

variable {V : Type u} [Fintype V] (b : Setup V)

lemma log_twelve : log b.d ^ 12 ≤ L4 b.d :=
  (pow_le_pow_left₀ (zero_le_one.trans b.large.growth.log_degree.le) b.large.log 12).trans
    ((pow_le_pow_right₀ b.large.regular.one (by decide : 12 ≤ 5000)).trans b.large.separate)

attribute [local instance 2500] Body.adjDec in
lemma body_degrees (v : V) : ∑ j : b.BodyID, j.val.degree v ≤ b.d := by
  change ∑ j ∈ b.P.attach, j.val.degree v ≤ b.d
  rw [Finset.sum_attach b.P (fun J => J.degree v), ← b.prepared.bundle.family.degree]
  exact (degree_le_of_le b.prepared.bundle.family.le).trans (b.prepared.bounded v).le

lemma body_limit (j : b.BodyID) (v : V) (hv : v ∈ verts j.val) :
    Protect.limit b.d j.val v = (j.val.degree v : ℝ) :=
  max_eq_right ((log_floor b.large).trans ((b.expander j).degree v hv))

lemma pool_floor (i : b.Time) (j : b.BodyID) (v : V) (hv : v ∈ verts j.val) :
    log b.d ^ 12 ≤ ((b.Q i j.val).degree v : ℝ) := by
  have hd := b.large
  have hp := hd.pos
  have ht := (pow_pos hp 10).trans_le (b.time_bounds i).1
  have hl : 2 / L4 b.d ≤ 1 / L2 b.d ^ 12 := by
    rw [div_le_div_iff₀ hp (pow_pos hd.regular.pos _), one_mul]
    refine le_trans (mul_le_mul_of_nonneg_right
      (by linarith only [hd.regular.scale] : 2 ≤ L2 b.d)
      (pow_nonneg hd.regular.pos.le _)) ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ hd.regular.one (by decide : 12+1 ≤ 5000)).trans hd.separate
  refine le_trans ?_ (b.pools.degree i _ j.property v hv).1
  change log b.d ^ 12 ≤ b.time i * (share b.d j.val v - 1/L4 b.d)
  have he : 1 / L4 b.d ≤ share b.d j.val v - 1 / L4 b.d := by
    rw [le_sub_iff_add_le, ← add_div, one_add_one_eq_two]
    exact hl.trans ((b.expander j).share_le hd.regular hv)
  refine le_trans ?_ (mul_le_mul (b.time_bounds i).1 he (by positivity) ht.le)
  rw [← mul_div_assoc, mul_one, le_div_iff₀ hp]
  exact (mul_le_mul_of_nonneg_right b.log_twelve hp.le).trans
    (by simpa [sq] using pow_le_pow_right₀ hd.one (by decide : 2 ≤ 10))

lemma pool_limit (i : b.Time) (j : b.BodyID) (v : V) (hv : v ∈ verts j.val) :
    Protect.limit b.d (b.Q i j.val) v = ((b.Q i j.val).degree v : ℝ) :=
  max_eq_right (b.pool_floor i j v hv)

def allPools (a : b.BodyID × b.Time) := b.Q a.2 a.1.val

lemma pool_degrees (v : V) : ∑ a, (b.allPools a).degree v ≤ b.d := by
  rw [Fintype.sum_prod_type]
  refine le_trans (sum_le_sum ?_) (b.body_degrees v)
  intro j _
  let Q : b.Time → SimpleGraph V := fun i => b.Q i j.val
  have ha : Apart Q univ := fun i _ i' _ => b.pools.unique i i' _ j.property
  have hs : joined Q univ ≤ j.val := joined_le (fun i _ => b.pools.sub i _ j.property)
  exact (ha.degree v).ge.trans (degree_le_of_le hs)

noncomputable def permanentGraphs :=
  Sum.elim (neighborhoods (fun _ : Unit => b.ambient)) (neighborhoods b.allPools)

noncomputable def permanentBounds :=
  Sum.elim (fun _ : Unit × V => (b.d : ℝ))
    (Function.uncurry (fun a => Protect.limit b.d (b.allPools a)))

theorem permanent_graphs : Measures b.permanentGraphs b.permanentBounds 2 b.d := by
  have ha := protect_neighbors (F := fun _ : Unit => b.ambient)
    (R := fun _ _ => (b.d : ℝ)) (K := 1) (d := b.d)
    (fun _ v => Nat.cast_le.mpr (b.regular v).le)
    (fun _ _ => b.log_twelve.trans (four_le b.large))
    (fun v => by simp [b.regular v])
  have hp := protect_neighbors (F := b.allPools)
    (R := fun a => Protect.limit b.d (b.allPools a)) (K := 1) (d := b.d)
    (fun _ _ => le_max_right _ _) (fun _ _ => le_max_left _ _)
    (fun v => by rw [pow_one]; exact b.pool_degrees v)
  exact ha.combine hp (by exact_mod_cast b.transfer.two)

noncomputable def waitingGraphs :=
  Sum.elim (neighborhoods (group b.H b.R b.E)) (neighborhoods (core b.H b.S b.R b.E))

noncomputable def waitingBounds :=
  Sum.elim (Function.uncurry (fun a v =>
    max ((group b.H b.R b.E a).degree v : ℝ) (cost b.ks b.n a : ℝ)))
    (Function.uncurry (fun a => Protect.limit b.d (core b.H b.S b.R b.E a)))

lemma kernel_limit (a : Label b.ks) (v : V) (hv : (core b.H b.S b.R b.E a).degree v ≠ 0) :
    Protect.limit b.d (core b.H b.S b.R b.E a) v =
      ((core b.H b.S b.R b.E a).degree v : ℝ) :=
  max_eq_right ((b.groups.guard a).large v hv)

theorem waiting_graphs : Measures b.waitingGraphs b.waitingBounds 2 b.d := by
  have hk (v) : ∑ a, (group b.H b.R b.E a).degree v ≤ b.d ^ 1 := by
    refine le_trans (sum_le_sum (fun a _ => (b.groups.guard a).degree v)) ?_
    rw [pow_one, ← mul_sum, cost_sum b.schedule]
    exact b.identity.symm ▸ Nat.le_add_right _ 1
  have hs (a) : core b.H b.S b.R b.E a ≤ group b.H b.R b.E a :=
    fun _ _ he => ⟨he.1,(mem_inter.mp he.2).1⟩
  have hr := protect_neighbors (F := group b.H b.R b.E) (R := fun a v =>
    max ((group b.H b.R b.E a).degree v : ℝ) (cost b.ks b.n a : ℝ))
    (fun _ _ => le_max_left _ _) (fun a _ =>
      (b.log_twelve.trans (minimum_four b.large (minimum_cost b.schedule a))).trans
        (le_max_right _ _)) hk
  have hc := protect_neighbors (F := core b.H b.S b.R b.E)
    (R := fun a => Protect.limit b.d (core b.H b.S b.R b.E a)) (K := 1) (d := b.d)
    (fun _ _ => le_max_right _ _) (fun _ _ => le_max_left _ _)
    (fun v => (sum_le_sum fun a _ => degree_le_of_le (hs a)).trans (hk v))
  exact hr.combine hc (by exact_mod_cast b.transfer.two)

end LinearArboricity.Payment.Setup
