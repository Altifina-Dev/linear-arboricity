import LinearArboricity.PaymentClassify
import LinearArboricity.CutTransferMatchExits

/-! The terminal exit assertion in terms of actual paths. After
payments every expander of a small family stays inside the allowed
number of cancellations in each color. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V]
variable {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {v u : V}
    {c : ColorsAt b i s A}
    {z : Moves c W} {R : Moves.Places c}
open Cycles Cycles.StageRanks Cut Cut.Draw Cut.Join

namespace Ends

def Window {k : ℕ} (F : Fin k → SimpleGraph V) (d : ℕ)
    (e : Sym2 (Tip F)) (S : Finset (Sym2 V)) :=
  ∃ (x : Tip F), x ∈ e ∧ ∃ (a : Fin k), x.1 = a ∧ ∃ (u v : V) (p : (F a).Walk u v),
    (F a).Reachable x.2.1 u ∧ p.IsPath ∧ p.length = window d ∧ S = p.edges.toFinset

def Long {k : ℕ} (F : Fin k → SimpleGraph V) (d : ℕ) (e : Sym2 (Tip F)) :=
  ∃ S, Window F d e S

end Ends

def small (b : Setup V) (U : Finset b.BodyID) :=
  ∑ j ∈ U, Body.weight b.d j.val ≤ (1+b.θ/2)*b.d

def ExitReady (c : ColorsAt b i s A) :=
  ∀ R : Moves.Places c, Sites (Ends.mates c.F) R →
    (∀ j k v, ∀ x ∈ R j k v, x.1 = k ∧ x.2.1 = v) →
    (∀ j k v, (R j k v).card ≤ (c.T j).tag k v) →
    ∀ k (U : Finset b.BodyID), U.Nonempty → small b U →
      (∀ j ∈ U, ((∑ v, ((c.T j).tag k v - (R j k v).card) : ℕ):ℝ) ≤
        (b.d:ℝ) ^ ((1:ℝ)/5)) →
      (b.d:ℝ) / L2 b.d ^ 230 ≤ (exits (Ends.mates c.F) R (Ends.Long c.F b.d) k U).card

namespace small

variable {U : Finset b.BodyID}

lemma pos (j : b.BodyID) : 0 ≤ Body.weight b.d j.val :=
  (div_nonneg b.large.regular.dpos.le (pow_nonneg b.large.regular.pos.le _)).trans
    ((b.expander j).lower b.large.regular)

lemma sub {S : Finset b.BodyID} (h : small b U) (hs : S ⊆ U) : small b S :=
  (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => pos j)).trans h

lemma upper (h : small b U) (ht : b.θ ≤ 1) :
    ∑ j ∈ U, Body.weight b.d j.val ≤ 2*b.d :=
  h.trans (mul_le_mul_of_nonneg_right (by linarith) b.large.regular.dpos.le)

lemma size (h : small b U) (ht : b.θ ≤ 1) : (U.card:ℝ) ≤ L2 b.d ^ 25 := by
  have hh := (sum_le_sum (s := U) (fun j _ => (b.expander j).lower b.large.regular)).trans
    (h.upper ht)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (pow_pos b.large.regular.pos _)] at hh
  have hs : (U.card:ℝ) ≤ 2 * L2 b.d ^ 24 :=
    (mul_le_mul_iff_left₀ b.large.regular.dpos).mp (by linarith only [hh])
  rw [show 25 = 24+1 by rfl,pow_succ]
  refine hs.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [b.large.regular.scale])
    (pow_nonneg b.large.regular.pos.le _)

lemma individual (h : small b U) (ht : b.θ ≤ 1) {j : b.BodyID} (hj : j ∈ U) :
    Body.weight b.d j.val ≤ 2*b.d :=
  (single_le_sum (f := fun j : b.BodyID => Body.weight b.d j.val)
    (fun j _ => pos j) hj).trans (h.upper ht)

lemma local_small (h : small b U) (ht : b.θ ≤ 1) {j : b.BodyID} (hj : j ∈ U) :
    (c.T j).Small b.d := by
  unfold Task.Small
  rw [c.source.body]
  have hl := b.large.regular
  have hv := (div_le_iff₀ (pow_pos hl.pos _)).mp
    (((b.expander j).weight_le hl).trans (h.individual ht hj))
  have hd : 2 * L2 b.d ^ 12 ≤ (b.d:ℝ) := by
    refine (mul_le_mul_of_nonneg_right (by linarith only [hl.scale] : 2 ≤ L2 b.d)
      (pow_nonneg hl.pos.le _)).trans ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ hl.one (by decide : 12+1 ≤ 5000)).trans
      (b.large.separate.trans (four_le b.large))
  have he : ((verts j.val).card:ℝ) ≤ (b.d:ℝ) ^ 3 := by
    refine hv.trans ?_
    have ho : (1:ℝ) ≤ b.d := b.large.growth.degree.le
    refine le_trans ?_ (pow_le_pow_right₀ ho (by decide : 2 ≤ 3))
    linarith only [mul_le_mul_of_nonneg_right hd hl.dpos.le]
  exact_mod_cast he

end small

lemma exit_scale {d : ℕ} (h : Pool.Large d) : 2 * L3 d ≤ (d:ℝ)^((1:ℝ)/5) := by
  apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),show (1:ℝ)/5*(5:ℕ) = 1 by norm_num,
    Real.rpow_one]
  have hs : 2 ≤ L3 d := (h.growth.one _).trans (Nat.le_ceil _)
  have he : 2*L3 d ≤ L4 d :=
    (mul_le_mul_of_nonneg_right hs (by linarith)).trans
      ((sq (L3 d)).ge.trans (power_three h (by decide : 2 ≤ 5000)))
  exact (pow_le_pow_left₀ (by unfold L3; positivity) he 5).trans (power_four h (by decide))

lemma Moves.Assigned.supply (hr : z.Assigned R) (ht : b.θ ≤ 1) (h : ExitReady c) :
    ExitSupply (Ends.mates c.F) R (Ends.Long c.F b.d) (small b) b.d := by
  refine ⟨fun _ _ h h' => h'.sub h,fun _ h => h.size ht,?_⟩
  intro k U hu ha
  have hh (j k v) : (R j k v).card ≤ (c.T j).tag k v :=
    (hr.card j k v).le.trans (z.paid.available j k v).1
  refine h R hr.sites hr.place hh k U hu ha fun j hj => ?_
  have he (v) : (c.T j).tag k v - (R j k v).card = Job.loss z.p z.x j k v := by
    rw [hr.card]
    have := z.paid.counts j k v
    omega
  simp_rw [he]
  rw [z.paid.total]
  refine ((z.paid.inputs.data j).singles (ha.local_small ht hj) k).trans ?_
  rw [c.source.body]
  refine le_trans ?_ (exit_scale b.large)
  rw [div_le_iff₀ b.large.regular.dpos]
  have hp := b.large.regular.pos.le.trans (three_lower b.large)
  linarith only [mul_le_mul_of_nonneg_left (ha.individual ht hj) hp]

end LinearArboricity.Payment
