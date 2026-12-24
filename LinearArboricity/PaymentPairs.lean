import LinearArboricity.PaymentLocal
import LinearArboricity.WaitingProduct
import LinearArboricity.WaitingTransferReceiver
import LinearArboricity.Waiting

/-! Pairing the excesses of opposite signs in §10.2. A task records
the actual expander, free graph, pool and tag counts of one stage. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ}

structure Task (V : Type u) (k : ℕ) where
  J : SimpleGraph V
  R : SimpleGraph V
  Q : SimpleGraph V
  A : Finset V
  B : Finset V
  tag : Fin k → V → ℕ

namespace Task

variable (T : Task V k)

def left (c : Fin k) := ∑ x ∈ T.A, T.tag c x
def right (c : Fin k) := ∑ x ∈ T.B, T.tag c x
def plus (c : Fin k) := T.left c - T.right c
def minus (c : Fin k) := T.right c - T.left c
def cost (c : Fin k) := T.plus c + T.minus c
def balanced := ∑ c, T.left c = ∑ c, T.right c

structure Shape (d : ℕ) : Prop where
  sides : Sides T.J T.A
  union : T.A ∪ T.B = verts T.J
  disjoint : Disjoint T.A T.B
  pool : T.Q ≤ T.J
  free : T.R ≤ T.J
  expander : Expander T.J d
  bounded : Bounded T.J d
  small : ∀ c v, T.tag c v ≤ 2
  total : Waiting.Balanced T.J d k (fun x => ∑ c, T.tag c x)

variable {T}

lemma Shape.balance (h : T.Shape d) : T.balanced := by
  unfold balanced left right
  rw [sum_comm, sum_comm (s := univ) (t := T.B)]
  exact h.total.sides _ _ h.sides h.union h.disjoint

omit [Fintype V] in
lemma equal_costs (h : T.balanced) : ∑ c, T.plus c = ∑ c, T.minus c := by
  have hh (c) : T.plus c + T.right c = T.minus c + T.left c := by
    unfold plus minus
    omega
  have he : ∑ c, (T.plus c + T.right c) = ∑ c, (T.minus c + T.left c) :=
    sum_congr rfl fun c _ => hh c
  rw [sum_add_distrib, sum_add_distrib, h] at he
  exact Nat.add_right_cancel he

omit [Fintype V] in
lemma charge_eq (T : Task V k) (c : Fin k) :
    (T.cost c : ℝ) = |(T.left c : ℝ) - T.right c| := by
  unfold cost plus minus
  rcases le_total (T.left c) (T.right c) with hh | hh
  · rw [Nat.sub_eq_zero_of_le hh, zero_add, Nat.cast_sub hh, abs_of_nonpos (by
      exact sub_nonpos.mpr (Nat.cast_le.mpr hh))]
    ring
  · rw [Nat.sub_eq_zero_of_le hh, add_zero, Nat.cast_sub hh,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hh))]

omit [Fintype V] in
lemma cancel_balance (T : Task V k) (c : Fin k) :
    T.left c + T.minus c = T.right c + T.plus c := by
  unfold plus minus
  omega

end Task

structure Plan (T : Task V k) where
  count : ℕ
  first : Fin count → Fin k
  second : Fin count → Fin k
  first_count : ∀ c, (univ.filter fun i => first i = c).card = T.plus c
  second_count : ∀ c, (univ.filter fun i => second i = c).card = T.minus c

lemma copies (a : Fin k → ℕ) {n : ℕ} (h : n = ∑ c, a c) :
    ∃ f : Fin n → Fin k, ∀ c, (univ.filter fun i => f i = c).card = a c := by
  let e : Fin n ≃ Σ c, Fin (a c) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sigma, Fintype.card_fin]; simpa using h)
  refine ⟨fun i => (e i).1, fun c => ?_⟩
  have hh := Equiv.sum_comp e (fun x => if x.1 = c then (1:ℕ) else 0)
  rw [Fintype.sum_sigma] at hh
  have hu (z : Fin k) : (∑ _i : Fin (a z), if z = c then (1:ℕ) else 0) =
      if z = c then a z else 0 := by by_cases hz : z = c <;> simp [hz]
  simp_rw [hu] at hh
  simpa using hh

variable {T : Task V k}

omit [Fintype V] in
lemma Task.plan (h : T.balanced) : Nonempty (Plan T) := by
  obtain ⟨f, hf⟩ := copies T.plus rfl
  obtain ⟨g, hg⟩ := copies T.minus (Task.equal_costs h)
  exact ⟨⟨_, f, g, hf, hg⟩⟩

namespace Plan

variable (p : Plan T)

omit [Fintype V] in
lemma different (i : Fin p.count) : p.first i ≠ p.second i := by
  intro hi
  have ha : 0 < T.plus (p.first i) := by
    rw [← p.first_count]
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hb : 0 < T.minus (p.first i) := by
    rw [← p.second_count]
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi.symm⟩⟩
  unfold Task.plus at ha
  unfold Task.minus at hb
  omega

lemma sum_copies {n : ℕ} (f : Fin n → Fin k) (w : Fin k → ℝ) :
    ∑ i, w (f i) = ∑ c, (univ.filter (fun i => f i = c)).card * w c := by
  have hh (c) : (univ.filter fun i => f i = c).card * w c =
      ∑ i, if f i = c then w c else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  simp_rw [hh]
  rw [sum_comm (s := (univ : Finset (Fin k)))]
  simp

omit [Fintype V] in
lemma first_sum (w : Fin k → ℝ) :
    ∑ i, w (p.first i) = ∑ c, T.plus c * w c := by
  rw [sum_copies]
  simp_rw [p.first_count]

omit [Fintype V] in
lemma second_sum (w : Fin k → ℝ) :
    ∑ i, w (p.second i) = ∑ c, T.minus c * w c := by
  rw [sum_copies]
  simp_rw [p.second_count]

omit [Fintype V] in
lemma prices (w : Fin k → ℝ) :
    ∑ i, (w (p.first i) + w (p.second i)) = ∑ c, T.cost c * w c := by
  rw [sum_add_distrib, p.first_sum, p.second_sum, ← sum_add_distrib]
  exact sum_congr rfl fun c _ => by rw [Task.cost, Nat.cast_add, add_mul]

omit [Fintype V] in
lemma size : 2 * p.count = ∑ c, T.cost c := by
  have h := p.prices (fun _ => 1)
  simp only [one_add_one_eq_two, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h
  rw [mul_comm] at h
  exact_mod_cast h

end Plan

abbrev Job {T : I → Task V k} (p : ∀ i, Plan (T i)) := Σ i, Fin (p i).count

end LinearArboricity.Payment

/-! The estimates on tags used by §10. The normalizations follow
the split tests, with the two vertex weights kept explicit. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ} {T : Task V k}
  {v u : V} {c c' : Fin k} {q t ε K ι : ℝ} {X Y S : Finset V}

namespace Task

noncomputable def center (T : Task V k) (d : ℕ) (c : Fin k) (v : V) :=
  (T.tag c v : ℝ)/2 - share d T.J v

noncomputable def joint (T : Task V k) (u v : V) :=
  (∑ c, (T.tag c u : ℝ) * T.tag c v) / 4

def Coefficient (T : Task V k) (d : ℕ) (g : V → ℝ) :=
  g = (fun _ => 1) ∨ g = (fun v => 1 / share d T.J v)

def Region (T : Task V k) (q t : ℝ) (Y : Finset V) (s : ℝ) :=
  ((Y = T.A ∨ Y = T.B) ∧ s = (verts T.J).card) ∨
    ∃ v ∈ verts T.J, (Y = T.Q.neighborFinset v ∧ s = t) ∨
      (Y = T.R.neighborFinset v ∧ s = 2*q)

def Small (T : Task V k) (d : ℕ) := (verts T.J).card ≤ d^3

structure Data (T : Task V k) (d : ℕ) (q t ε K ι : ℝ) (X : Finset V) : Prop extends T.Shape d where
  positive : 0 < t
  stages : Stage.minimum d ≤ k
  size : k ≤ d
  degree : ∀ v ∈ verts T.J,
    t * (share d T.J v - 1 / L4 d) ≤ T.Q.degree v ∧
      (T.Q.degree v : ℝ) ≤ t * (share d T.J v + 1 / L4 d)
  scalar : ∀ c Y s, T.Region q t Y s → ∀ g, T.Coefficient d g →
    |∑ v ∈ Y, g v * T.center d c v| ≤ L4 d ^ (-(3 : ℝ)/4) * s
  product : ∃ δ : V → V → ℝ, (∀ u v, 0 ≤ δ u v) ∧
    (∀ u, ∑ v, δ u v ≤ (k : ℝ) * L2 d ^ 600) ∧
    ∀ u v, u ≠ v → |T.joint u v - k * share d T.J u * share d T.J v| ≤
      8 + L2 d ^ 2 * ((k:ℝ) / L4 d) + δ u v
  blocked : ∀ c, ∑ v ∈ X, (T.tag c v : ℝ) ≤ 2 * ι * Body.weight d T.J
  singles : T.Small d → ∀ c, (T.cost c : ℝ) ≤ L3 d * weight d T.J / d
  sum_small : T.Small d → ∑ c, (T.cost c : ℝ) ≤ K * weight d T.J * ε
  sum_large : ¬T.Small d → ∑ c, (T.cost c : ℝ) ≤ (verts T.J).card / L4 d ^ 3

namespace Shape

variable (h : T.Shape d)
include h

lemma left_sub : T.A ⊆ verts T.J := h.union ▸ subset_union_left
lemma right_sub : T.B ⊆ verts T.J := h.union ▸ subset_union_right

lemma to_right (hu : u ∈ T.A) (he : T.Q.Adj u v) : v ∈ T.B := by
  have hh : v ∈ verts T.J := mem_verts.mpr ⟨u, (h.pool he).symm⟩
  rw [← h.union] at hh
  exact (mem_union.mp hh).resolve_left ((h.sides _ _ (h.pool he)).mp hu)

lemma to_left (hv : v ∈ T.B) (he : T.Q.Adj u v) : u ∈ T.A :=
  (h.sides _ _ (h.pool he)).mpr (fun hu => disjoint_left.mp h.disjoint hu hv)

lemma share_pos (hd : Pool.Large d) (hu : u ∈ verts T.J) : 0 < share d T.J u :=
  lt_of_lt_of_le (one_div_pos.mpr (pow_pos hd.regular.pos 12)) (h.expander.share_le hd.regular hu)

lemma share_upper (hd : Pool.Large d) (u : V) : share d T.J u ≤ 1 := by
  rw [share, div_le_iff₀ hd.regular.denom, one_mul, le_sub_iff_add_le]
  exact_mod_cast (show T.J.degree u + 1 ≤ d from h.bounded u)

lemma weight_pos (hd : Pool.Large d) : 0 < weight d T.J :=
  lt_of_lt_of_le (div_pos (zero_lt_one.trans hd.regular.degree) (pow_pos hd.regular.pos 24))
    (h.expander.lower hd.regular)

lemma weight_upper (hd : Pool.Large d) : weight d T.J ≤ (verts T.J).card := by
  rw [weight_verts]
  simpa using sum_le_sum (s := verts T.J) (fun u _ => h.share_upper hd u)

lemma weight_lower (hd : Pool.Large d) : ((verts T.J).card : ℝ) ≤ weight d T.J * L2 d ^ 12 :=
  (div_le_iff₀ (pow_pos hd.regular.pos _)).mp (h.expander.weight_le hd.regular)

lemma weight_half : 2 * ∑ u ∈ T.A, share d T.J u = weight d T.J := by
  have hh : ∑ u ∈ T.A, share d T.J u = ∑ u ∈ T.B, share d T.J u := by
    unfold share
    rw [← Body.sum_div, ← Body.sum_div, ← Nat.cast_sum, ← Nat.cast_sum,
      Waiting.sides_eq h.sides h.union h.disjoint le_rfl]
  rw [weight_verts, ← h.union, sum_union h.disjoint, two_mul, hh]

end Shape

end Task

end LinearArboricity.Payment
