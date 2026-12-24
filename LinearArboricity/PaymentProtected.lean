import LinearArboricity.PaymentState
import LinearArboricity.MoreMeasures
import LinearArboricity.WaitingTagMeasures

/-! Protect every current color's tags along with all pre-existing
tests. The uniform payment rate is obtained from the common intervals. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ} {q t ε K ι : ℝ} {M G H : SimpleGraph V} {X Y S : Finset V}
    {T : I → Task V k} {r : ℕ} {v u : V} {j : I} {c : Fin k} {U : Finset (Finset V)} {a : Bool}
    {p : ∀ i, Plan (T i)} {w : Job p} {e : V × V} {x : Job p → V × V}

open Job

structure Supported (T : I → Task V k) (d : ℕ) : Prop where
  bound : ∀ v, ∑ j, ∑ c, (T j).tag c v ≤ d
  outside : ∀ j v, v ∉ verts (T j).J → ∀ c, (T j).tag c v = 0

lemma Frame.supported {z n : ℕ} {L : SimpleGraph V} {s C : ℝ} {W : Finset V}
    {P : Finset (SimpleGraph V)} {ks : List ℕ}
    {i last : Fin ks.length} {Q : Fin ks.length → SimpleGraph V → SimpleGraph V}
    {D : ↥P → SimpleGraph V} {m : ↥P → Fin ks.length → V → ℕ} {b : ↥P → V → ℕ}
    {T : ↥P → Task V (ks.get i)} (h : Frame d n z s C ι L W X P ks i last Q D m b T) :
    Supported T d := by
  have ht (j : ↥P) (v) : ∑ c, (T j).tag c v ≤ j.val.degree v := by
    rw [h.split, (h.tags j).cover]
    exact (single_le_sum (f := fun a => m j a v) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans (Nat.le_add_left _ _)
  constructor
  · intro v
    refine (sum_le_sum (fun j _ => ht j v)).trans ?_
    have he := h.family.degree v
    rw [← sum_attach P] at he
    exact he.ge.trans ((degree_le_of_le h.family.le).trans (h.bounded v).le)
  · intro j v hv c
    rw [h.body] at hv
    exact Nat.eq_zero_of_le_zero ((single_le_sum (f := fun a => (T j).tag a v)
      (fun _ _ => Nat.zero_le _) (mem_univ c)).trans ((ht j v).trans (degree_out hv).le))

noncomputable def colorMeasure (T : I → Task V k) (i : I × Fin k) :=
  Waiting.tags 1 ((T i.1).tag i.2) univ

noncomputable def colorSize (T : I → Task V k) (d : ℕ) (i : I × Fin k) :=
  2 * Body.weight d (T i.1).J

lemma Inputs.total_color (h : Inputs T d q t ε K ι X) (ht : Supported T d)
    (j : I) (c : Fin k) : ∑ v, colorMeasure T (j,c) v ≤ 2 * Body.weight d (T j).J := by
  have hh := h.data j
  have hd := h.large
  have hs := hh.scalar c _ _ (.inl ⟨.inl rfl,rfl⟩) _ (.inl rfl)
  have ht' := hh.scalar c _ _ (.inl ⟨.inr rfl,rfl⟩) _ (.inl rfl)
  simp only [one_mul, Task.center, sum_sub_distrib] at hs ht'
  have hw : L4 d ^ (-(3:ℝ)/4) * (verts (T j).J).card ≤ Body.weight d (T j).J * (1 / 100) := by
    refine (mul_le_mul_of_nonneg_left (hh.toShape.weight_lower hd)
      (Real.rpow_nonneg hd.pos.le _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (small_scalar hd) (hh.toShape.weight_pos hd).le
  have he : ∑ v, ((T j).tag c v:ℝ)/2 = ∑ v ∈ verts (T j).J, ((T j).tag c v:ℝ)/2 := by
    symm
    exact sum_subset (subset_univ _) fun v _ hv => by rw [ht.outside j v hv, Nat.cast_zero,zero_div]
  have hw' := weight_verts d (T j).J
  rw [← hh.union,sum_union hh.disjoint] at hw'
  simp only [colorMeasure,Waiting.tags, mem_univ, if_true,Nat.cast_one,mul_one]
  rw [he,← hh.union,sum_union hh.disjoint]
  linarith only [(abs_le.mp hs).2, (abs_le.mp ht').2, hw, hw', hh.toShape.weight_pos hd]

lemma Inputs.protection (h : Inputs T d q t ε K ι X) (ht : Supported T d) :
    Protect.Measures (colorMeasure T) (colorSize T d) 1 d := by
  refine Waiting.tag_measures h.large (fun a : I × Fin k => (T a.1).J)
    (fun a => (T a.1).tag a.2) (fun _ => 1) (fun _ => univ)
    (fun a => (h.data a.1).expander) (fun a v => (h.data a.1).small _ v)
    (fun a => h.total_color ht a.1 a.2) ?_
  intro v
  rw [Fintype.sum_prod_type, pow_one]
  exact ht.bound v

namespace Chosen

variable (h : Chosen T d r q t ε K ι X M U p x) {A : Type*} [Fintype A]
    {μ : A → V → ℝ} {N : A → ℝ}
include h

theorem protected_mass (hm : Protect.Measures μ N r d) (hu : Protect.Intervals μ d r U)
    (i : A) : ∑ v ∈ blocked M x, μ i v ≤ 8192 * (K * ε) * N i := by
  have hd := h.tests.growth
  have hp := hd.pos
  have hh : 1 ≤ log d := by linarith only [hd.log]
  have he := mul_pos h.inputs.cost_pos h.inputs.positive
  have ha : 4096 * (K * ε) ≤ 1 := by linarith only [h.inputs.small]
  have hl := hu.loss hm i (by positivity) ha (blocked M x) (fun _ => h.interval)
  have hw : (Transfer.width d : ℝ) ≤ 2 * log d ^ 6 := by
    unfold Transfer.width
    linarith only [Nat.ceil_lt_add_one (pow_nonneg hp.le 6), one_le_pow₀ (n := 6) hh]
  have hy : log d ^ 9 ≤ K * ε * N i := by
    refine le_trans ?_ (mul_le_mul
      (h.inputs.eps.trans (le_mul_of_one_le_left h.inputs.positive.le h.inputs.cost))
      (hm.large i) (by positivity) he.le)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
  linarith only [hl, hw, hy, pow_le_pow_right₀ hh (show 6 ≤ 9 by decide),
    pow_nonneg hp.le 6]

lemma blocked_after (j : I) (c : Fin k)
    (hb : ∑ v ∈ blocked M x, colorMeasure T (j,c) v ≤ ι/4 * colorSize T d (j,c)) :
    ∑ v ∈ X ∪ blocked M x, (tokens p x j c v : ℝ) ≤ 3 * ι * Body.weight d (T j).J := by
  have hs := (h.inputs.data j).blocked c
  simp only [colorMeasure,Waiting.tags, mem_univ, if_true,Nat.cast_one,mul_one,
    colorSize, ← Body.sum_div] at hb
  refine (sum_le_sum (fun v _ => Nat.cast_le.mpr (h.available j c v).1)).trans ?_
  have hi : (∑ v ∈ X ∪ blocked M x, ((T j).tag c v:ℝ)) +
      ∑ v ∈ X ∩ blocked M x, ((T j).tag c v:ℝ) =
      (∑ v ∈ X, ((T j).tag c v:ℝ)) + ∑ v ∈ blocked M x, ((T j).tag c v:ℝ) :=
    sum_union_inter
  linarith only [hi,hs,hb, sum_nonneg (s := X ∩ blocked M x)
    (fun v _ => Nat.cast_nonneg (α := ℝ) ((T j).tag c v))]

end Chosen
end LinearArboricity.Payment
