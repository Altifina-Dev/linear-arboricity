import LinearArboricity.PaymentSetup
import LinearArboricity.TagJoint

/-! The subjects of the tag tests before a single color is assigned.
The two matrices and all four types of vertex sets depend only on the
physical graphs, so all values in the tag field are allowed here. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V]
variable {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {J : SimpleGraph V} {v u : V}
    {T : b.Tasks i}

namespace Setup

variable (b : Setup V)

lemma growth : Growth 3000 b.d := by
  have hh := b.large.sizes
  refine ⟨hh.degree,hh.log_degree,?_,?_⟩
  · have hh' := hh.log_log
    norm_num at hh' ⊢
    linarith only [hh']
  · exact (pow_le_pow_right₀ (one_le_two.trans (hh.one 4))
      (show 2*3000 ≤ 2*5000 by decide)).trans hh.last

lemma time_bounds (i : b.Time) :
    L4 b.d ^ 10 ≤ b.time i ∧ b.time i ≤ 2 * b.quota i := by
  have hr := b.large.tau
  have hh := Pool.target_bounds (Pool.schedule_drop b.schedule i.val)
    (Pool.drop_nonempty i) hr.1 hr.2
  exact ⟨(Stage.minimum_bound _).trans ((le_mul_of_one_le_left
    (Nat.cast_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans hh.1),hh.2.2⟩

lemma expander (j : b.BodyID) : Expander j.val b.d :=
  b.prepared.bundle.family.expander _ j.property

attribute [local instance 2500] Body.adjDec

lemma bound (j : b.BodyID) (v : V) : share b.d j.val v ≤ 1 := by
  have hh : j.val.degree v < b.d := lt_of_le_of_lt
    (degree_le_of_le (b.prepared.bundle.family.sub _ j.property)) (b.prepared.bounded v)
  rw [share,div_le_iff₀ b.large.regular.denom,one_mul,le_sub_iff_add_le]
  exact_mod_cast (show j.val.degree v + 1 ≤ b.d from hh)

lemma order (j : b.BodyID) : L4 b.d ^ 5 ≤ ((verts j.val).card:ℝ) := by
  have hd := b.large
  refine le_trans ?_ (b.expander j).order
  rw [floorDeg, le_div_iff₀ (pow_pos hd.regular.pos _)]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.regular.pos.le
    (four_lower hd) 12) (pow_nonneg hd.pos.le _)) ?_
  rw [← pow_add]
  exact (pow_le_pow_right₀ hd.one (by decide : 5 + 12 ≤ 33)).trans hd.growth.four_le

lemma stages (i : b.Time) : b.ks.get i ≤ b.d := by
  have he := b.identity
  have hh := fall b.schedule i
  have hd : decay i.val ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  exact (Nat.cast_le.mp (hh.trans (mul_le_of_le_one_left (by positivity) hd))).trans
    (by omega)

lemma pool_degree (i : b.Time) (j : b.BodyID) (v : V) :
    ((b.Q i j.val).degree v:ℝ) ≤ 2 * b.time i := by
  have ht := (pow_pos b.large.pos 10).trans_le (b.time_bounds i).1
  by_cases hv : v ∈ verts j.val
  · refine (b.pools.degree i _ j.property v hv).2.trans ?_
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by
      linarith only [b.bound j v,one_div_le_one_div_of_le zero_lt_one b.large.one]) ht.le
  · have hz := Nat.eq_zero_of_le_zero ((degree_le_of_le (v := v)
      (b.pools.sub i _ j.property)).trans (degree_out hv).le)
    rw [hz,Nat.cast_zero]
    exact mul_nonneg (by norm_num) ht.le

end Setup

namespace Position

variable (s : Position b i.val)

lemma all_degree (j : b.BodyID) (v : V) : ((s.D j).degree v:ℝ) ≤ 2 * (2 * b.quota i) := by
  have hh := (abs_le.mp ((s.state j).error (b.ready.tagged _ j.property) v)).2
  have ht : 8 ≤ Stage.minimum b.d := by
    have hu := minimum_four b.large (le_refl (Stage.minimum b.d))
    exact_mod_cast (show (8:ℝ) ≤ Stage.minimum b.d by
      linarith only [hu,small_constant b.large])
  have he : 8 * (((waiting i).card:ℝ)+1) ≤ b.quota i := by
    unfold Setup.quota
    rw [mul_comm]
    exact_mod_cast (Nat.mul_le_mul_left ((waiting i).card+1) ht).trans (error_budget b.schedule i)
  have hy := mul_le_mul_of_nonneg_left (b.bound j v)
    (by positivity : 0 ≤ 2 * (Waiting.budget b.n b.ks i:ℝ))
  unfold Setup.quota at he ⊢
  linarith only [hh,he,hy,Nat.cast_nonneg (α := ℝ) (Waiting.budget b.n b.ks i)]

lemma sites (h : Matches (i := i) b.P b.Q s.D T) (j : b.BodyID) :
    Fragments.Sites (T j) b.d (b.quota i) (b.time i) := by
  have he : Expander (T j).J b.d := by rw [h.body]; exact b.expander j
  refine ⟨he, he.size, fun Y z hy => ?_⟩
  have hl := (pow_le_pow_right₀ b.large.one (by decide : 5 ≤ 10)).trans (b.time_bounds i).1
  rcases hy with ⟨ha,rfl⟩ | ⟨v, _, (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩
  · have hh : Y ⊆ verts j.val := by
      rw [← h.union]
      rcases ha with rfl | rfl
      · exact subset_union_left
      · exact subset_union_right
    rw [h.body]
    refine ⟨hh, (Nat.cast_le.mpr (card_le_card hh)).trans ?_, b.order j⟩
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)
  · rw [h.body,h.reserve]
    exact ⟨fun u hu => mem_verts.mpr
      ⟨v,(b.pools.sub _ _ j.property ((mem_neighborFinset _ _ _).mp hu)).symm⟩,
      b.pool_degree i j v, hl⟩
  · rw [h.body,h.free_edges]
    have hs : free (s.D j) (fun a => b.Q a j.val) i ≤ s.D j := fun _ _ he => he.1
    exact ⟨fun u hu => mem_verts.mpr
      ⟨v,((s.state j).sub (hs ((mem_neighborFinset _ _ _).mp hu))).symm⟩,
      (Nat.cast_le.mpr (degree_le_of_le hs)).trans (s.all_degree j v),
      hl.trans (b.time_bounds i).2⟩

lemma pool_start (h : Matches (i := i) b.P b.Q s.D T) (j : b.BodyID) :
    Cut.PoolStart (T j).J (T j).Q (T j).A (T j).B b.d (b.time i) := by
  rw [h.body,h.reserve]
  have hs : L4 b.d ≤ b.time i :=
    (le_self_pow₀ b.large.one (by decide : 10 ≠ 0)).trans (b.time_bounds i).1
  exact Cut.pool_start b.pools b.growth b.large.regular i hs (b.expander j)
    j.property (h.disjoint j) (h.union j) (h.left j)

theorem subjects (h : Matches (i := i) b.P b.Q s.D T) :
    Fragments.Subjects T b.d (b.quota i) (b.time i) := by
  have hd := b.large
  refine ⟨hd, ?_, cost_lower b.schedule i, b.stages i, s.sites h, ?_, ?_⟩
  · linarith only [(b.time_bounds i).1,pow_nonneg hd.pos.le 10]
  · intro v
    have hh := b.prepared.bundle.family.overlap hd.regular b.prepared.bounded v
    refine le_trans ?_ ((Nat.cast_le.mp (hh.trans
      (first_power hd (show 12 ≤ 5000 by decide)))).trans hd.dom)
    refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ he => Subtype.ext he)
    intro j hj
    have hv := (mem_filter.mp hj).2
    rw [h.body] at hv
    exact mem_filter.mpr ⟨j.property,hv⟩
  · intro j a
    have hh := s.pool_start h j
    cases a
    · have he := hh.dual
      rw [Cut.array_swap] at he
      exact he
    · exact hh.bounds

end Position
end LinearArboricity.Payment
