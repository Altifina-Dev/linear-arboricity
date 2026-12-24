import LinearArboricity.PaymentGuards

/-! The protected family for the actual waiting groups. Its two new
entries per group and vertex are real and kernel neighborhoods. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V] {d q r n t i : ℕ} {w K D θ ρ : ℝ} {M G J H L M₀ : SimpleGraph V}
    {X Y S Z : Finset V} {U : Finset (Finset V)} {P : Finset (SimpleGraph V)} {ks : List ℕ}
    {L' M' : SimpleGraph V} {a : V → V → ℕ} {rank : V → ℕ} {o : V → V → Bool}
    {R : Finset (Sym2 V)} {E : Fin ks.length → Finset (Sym2 V)}

abbrev Label (ks : List ℕ) := Option (Fin ks.length)

def cost (ks : List ℕ) (n : ℕ) : Label ks → ℕ := fun j => j.elim n ks.get

def group (H : SimpleGraph V) (R : Finset (Sym2 V))
    (E : Fin ks.length → Finset (Sym2 V)) (j : Label ks) := portion H (j.elim R E)

noncomputable def core (H : SimpleGraph V) (S : Finset V) (R : Finset (Sym2 V))
    (E : Fin ks.length → Finset (Sym2 V)) (j : Label ks) :=
  portion H (j.elim R E ∩ kernelSet H S)

noncomputable def tests (U : Finset (Finset V)) (P : Finset (SimpleGraph V))
    (H : SimpleGraph V) (S : Finset V) (R : Finset (Sym2 V))
    (E : Fin ks.length → Finset (Sym2 V)) :=
  watch U P (group H R E) (core H S R E)

noncomputable def sizes (U : Finset (Finset V)) (P : Finset (SimpleGraph V))
    (H : SimpleGraph V) (S : Finset V) (R : Finset (Sym2 V))
    (E : Fin ks.length → Finset (Sym2 V)) (d n : ℕ) :=
  allowance U P (core H S R E) d (cost ks n)

lemma Scales.preliminary (h : Scales d w K) (i : ℕ) :
    324 * (1/log d) ≤ iota w / (2 * sep w i) := by
  have hh : 648 ≤ log d ^ ((1:ℝ)/4) := by linarith only [h.constant,h.log_bound]
  have he := (h.base i).bound hh
  have hp := (h.base i).positive_log
  have hs := (h.base i).positive_cost
  rw [div_le_div_iff₀ hp hs] at he
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ hp (by positivity)]
  linarith only [he]

lemma minimum_cost (hs : Stage.Schedule (Stage.minimum d) q ks n) (j : Label ks) :
    Stage.minimum d ≤ cost ks n j := by
  cases j with
  | none => exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hs.remainder.1
  | some j => exact cost_lower hs j

theorem cost_sum (hs : Stage.Schedule (Stage.minimum d) q ks n) :
    ∑ j, cost ks n j = q := by
  rw [Fintype.sum_option]
  change n + (∑ j, ks.get j) = q
  rw [← Fin.sum_ofFn, List.ofFn_get,add_comm]
  exact hs.sum

structure Groups (H : SimpleGraph V) (S X : Finset V) (d n : ℕ)
    (R : Finset (Sym2 V)) (E : Fin ks.length → Finset (Sym2 V)) : Prop where
  guard : ∀ j : Label ks, Coarse.Guard H S X d (cost ks n j) (j.elim R E)

theorem groups (h : ReadyGroups G L M₀ H U P S Z q d ks n a rank o L' M' X R E)
    (hb : Body.Prepared G L M₀ H P d ρ θ)
    (hd : Pool.Large d) (hr : Transfer.Large r d)
    (hg : G.IsRegularOfDegree d) (hi : Cover.Initial G U d L M₀ Z)
    (he : d = 2*q+1) (hs : Stage.Schedule (Stage.minimum d) q ks n) :
    Groups H S X d n R E := by
  have hh := Coarse.ready_guards h hb hd hr hg hi he hs
  refine ⟨?_⟩
  rintro (_|j)
  · exact hh.1
  · exact hh.2 j

namespace Groups

variable (h : Groups H S X d n R E)
include h

theorem protect (hd : Pool.Large d) (hs : Stage.Schedule (Stage.minimum d) q ks n)
    (he : d = 2*q+1) (hp : Protect.Measures (Protect.test U P) (Protect.ceiling U P d) 4 d) :
    Protect.Measures (tests U P H S R E) (sizes U P H S R E d n) 5 d := by
  refine watch_all hd hp (minimum_cost hs) (fun j => (h.guard j).degree)
    (fun j _ _ he => ⟨he.1,(mem_inter.mp he.2).1⟩) ?_
  intro v
  refine (sum_le_sum (fun j _ => (h.guard j).degree v)).trans ?_
  rw [← mul_sum,cost_sum hs]
  omega

variable (b : Limits d w K D i t)
    (hh : History d w K (tests U P H S R E) (sizes U P H S R E d n) X Y i t)
include hh b

theorem neighbors (j : Label ks) (v : V) :
    (degIn (group H R E j) Y v : ℝ) ≤ iota w * cost ks n j / sep w i ∧
    (degIn (group H R E j) Y v : ℝ) ≤ iota w * cost ks n j ∧
    (degIn (core H S R E j) Y v : ℝ) ≤ iota w * (core H S R E j).degree v := by
  have he := b.scales.preliminary i
  have hu : (degIn (group H R E j) X v : ℝ) ≤ iota w * cost ks n j / (2 * sep w i) := by
    rw [mul_div_right_comm]
    exact ((h.guard j).real v).trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
  have hl := hh.real_neighbors b j v hu
  refine ⟨hl.1,hl.2,hh.kernel_neighbors b j v ((h.guard j).large v) ?_⟩
  refine ((h.guard j).core v).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have hw : iota w / (2 * sep w i) ≤ iota w / 2 :=
    div_le_div_of_nonneg_left b.scales.iota_pos.le (by norm_num)
      (le_mul_of_one_le_right (by norm_num) (b.scales.base i).cost)
  linarith only [he,hw,one_div_pos.mpr (b.scales.base i).positive_log]

end Groups
end LinearArboricity.Payment
