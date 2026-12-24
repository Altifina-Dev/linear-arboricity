import LinearArboricity.PaymentProtected
import LinearArboricity.PaymentScales

/-! Payment of one actual stage. In addition to the concrete graph and
count conclusions of Chosen, arbitrary protected tests survive, and
the tags at all blocked vertices satisfy (blockedafter). -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting

universe u

attribute [local instance 2500] Body.adjDec

variable {V : Type u} [Fintype V] {d n z r : ℕ} {s C ι : ℝ} {M G H L : SimpleGraph V}
    {X W : Finset V} {U : Finset (Finset V)} {P : Finset (SimpleGraph V)} {ks : List ℕ}
    {i last : Fin ks.length} {Q : Fin ks.length → SimpleGraph V → SimpleGraph V}
    {D : ↥P → SimpleGraph V} {m : ↥P → Fin ks.length → V → ℕ} {b : ↥P → V → ℕ}
    {T : ↥P → Task V (ks.get i)}

open Job

variable {w : ℝ} {A : Type*} [Fintype A] {μ : A → V → ℝ} {N : A → ℝ}

structure Paid {I : Type*} [Fintype I] {k : ℕ} (T : I → Task V k) (d r : ℕ)
    (q t ε K ι : ℝ) (G H M : SimpleGraph V) (X : Finset V)
    (μ : A → V → ℝ) (N : A → ℝ) (U : Finset (Finset V)) (p : ∀ j, Plan (T j))
    (x : Job p → V × V) : Prop extends Chosen T d r q t ε K ι X M U p x where
  receiver : Transfer.Receiver G (enlarged H M x) (spare M x) (X ∪ blocked M x)
  protection : ∀ a, ∑ v ∈ blocked M x, μ a v ≤ 8192 * (K * ε) * N a
  after : ∀ j c, ∑ v ∈ X ∪ blocked M x, ((T j).tag c v : ℝ) ≤
    3 * ι * weight d (T j).J

lemma Chosen.after_tags {I : Type*} [Fintype I] {k : ℕ} {T : I → Task V k}
    {q t ε K : ℝ} {p : ∀ j, Plan (T j)} {x : Job p → V × V}
    (h : Chosen T d r q t ε K ι X M U p x) (j : I) (c : Fin k)
    (hb : ∑ v ∈ blocked M x, colorMeasure T (j,c) v ≤ ι/4 * colorSize T d (j,c)) :
    ∑ v ∈ X ∪ blocked M x, ((T j).tag c v : ℝ) ≤ 3 * ι * Body.weight d (T j).J := by
  have hs := (h.inputs.data j).blocked c
  simp only [colorMeasure,Waiting.tags, mem_univ, if_true,Nat.cast_one,mul_one,
    colorSize, ← Body.sum_div] at hb
  have hi : (∑ v ∈ X ∪ blocked M x, ((T j).tag c v:ℝ)) +
      ∑ v ∈ X ∩ blocked M x, ((T j).tag c v:ℝ) =
      (∑ v ∈ X, ((T j).tag c v:ℝ)) + ∑ v ∈ blocked M x, ((T j).tag c v:ℝ) :=
    sum_union_inter
  linarith only [hi,hs,hb, sum_nonneg (s := X ∩ blocked M x)
    (fun v _ => Nat.cast_nonneg (α := ℝ) ((T j).tag c v))]

namespace Frame

variable (h : Frame d n z (sep w i.val) C (Waiting.iota w) L W X P ks i last Q D m b T)
include h

lemma length : (ks.length:ℝ) ≤ 4 * log d := by
  have hh := h.identity
  have hz : (0:ℝ) < z := by
    have := (Stage.minimum_power d).pos
    have := h.schedule.remainder.1
    have := h.schedule.sum
    exact_mod_cast (show 0 < z by omega)
  exact h.schedule.length.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log hz (by exact_mod_cast (show z ≤ d by omega))) (by norm_num))

lemma index : ((i.val+1:ℕ):ℝ) ≤ 4 * log d :=
  (Nat.cast_le.mpr i.isLt).trans h.length

theorem pay (hs : Scales d w (10*C)) (hc : 1 ≤ C) (hc' : C ≤ L2 d)
    (hl : L ≤ G) (hr : Transfer.Receiver G H M X)
    (hm : ∀ j u v, (D j).Adj u v → ¬M.Adj u v)
    (hp : Protect.Measures μ N r d) (hd : Transfer.Large (max r 1 + 1) d) :
    ∃ (U : Finset (Finset V)) (p : ∀ j, Plan (T j)) (x : Job p → V × V),
      Paid T d (max r 1 + 1) (Waiting.budget n ks i) (Pool.time (tau d) n ks i)
        (fee d w i.val) (10*C) (Waiting.iota w) G H M X μ N U p x := by
  have hin := h.inputs hc hc' (hs.base i.val).positive_cost (hs.small h.index) hs.iota_bound
  have hboth := hp.combine (hin.protection h.supported) (by exact_mod_cast hd.two)
  obtain ⟨U,hu⟩ := hboth.intervals hd
  obtain ⟨p,x,hx⟩ := choose_payments hin (h.tests hd hr hu)
  refine ⟨U,p,x,hx,hx.receive (h.ready hl hr hm),fun a => ?_,fun j c => ?_⟩
  · exact hx.protected_mass hboth hu (Sum.inl a)
  · refine hx.after_tags j c ((hx.protected_mass hboth hu (Sum.inr (j,c))).trans ?_)
    change 8192 * (10*C * fee d w i.val) * colorSize T d (j,c) ≤ _
    have hn : 0 ≤ colorSize T d (j,c) :=
      mul_nonneg (by norm_num) ((h.shape j).weight_pos h.large).le
    exact mul_le_mul_of_nonneg_right (by
      linarith only [hs.current h.index, hs.iota_pos]) hn

variable {p : ∀ j, Plan (T j)} {x : Job p → V × V}
    (a : Paid T d r (Waiting.budget n ks i) (Pool.time (tau d) n ks i)
      (fee d w i.val) (10*C) (Waiting.iota w) G H M X μ N U p x)
include a
omit [Fintype A]

lemma holds (j : ↥P) : paid p x j ≤ D j := by
  refine (a.in_pool j).trans ?_
  rw [h.reserve]
  exact (h.state j).pools _ (by simp [pending])

lemma separate (hm : ∀ j u v, (D j).Adj u v → ¬(H ⊔ M).Adj u v) (j : ↥P) (u v : V)
    (he : (D j \ paid p x j).Adj u v) : ¬(enlarged H M x ⊔ spare M x).Adj u v := by
  rw [a.formula]
  rintro (hh | ⟨l,_,hl⟩)
  · exact hm j _ _ he.1 hh
  · have hh : j = l := Subtype.ext (h.family.unique _ j.property _ l.property u v
      ((h.state j).sub he.1) ((h.state l).sub (h.holds a l hl)))
    exact he.2 (hh ▸ hl)

lemma left_over (j : ↥P) : (T j).R ⊔ unused p x j ≤ D j \ paid p x j := by
  rintro u v (he|he)
  · rw [h.free_edges] at he
    refine ⟨he.1,fun hp => he.2 ⟨i, by simp [waiting], ?_⟩⟩
    change (Q i j.val).Adj u v
    rw [← h.reserve j]
    exact a.in_pool j hp
  · refine ⟨(h.state j).pools i (by simp [pending]) ?_,he.2⟩
    change (Q i j.val).Adj u v
    rw [← h.reserve j]
    exact he.1

theorem advance (j : ↥P) (F : Fin (ks.get i) → SimpleGraph V)
    (hf : Apart F univ) (hl : ∀ c, F c ≤ (T j).R ⊔ unused p x j)
    (hc : ∀ c v, (F c).degree v = tokens p x j c v) :
    State j.val (fun a => Q a j.val) (m j) (b j) (i.val+1)
      ((D j \ paid p x j) \ joined F univ) :=
  a.finish (h.state j) (pool_apart h.pools j.property i) (h.reserve j)
    (h.free_edges j) (h.split j) F hf hl hc

end Frame
end LinearArboricity.Payment
