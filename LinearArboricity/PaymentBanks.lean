import LinearArboricity.PaymentThin

/-! Pool lists are watched separately at each expander. Their
supports are large enough and only a bounded number meet a vertex. -/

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


open Terminal.Sequence

namespace Setup

variable (b : Setup V)

lemma relative : 1/L3 b.d^20 ≤ iota b.w := by
  have hp := b.large.growth.log_degree
  have hh : log b.d ≤ L3 b.d := b.large.log.trans (three_lower b.large)
  have hc := b.scales.base 0
  refine le_trans (one_div_le_one_div_of_le hc.positive_log
    (hh.trans (le_self_pow₀ (hp.le.trans hh) (by decide : 20 ≠ 0)))) ?_
  exact (hc.bound (Real.one_le_rpow hp.le (by norm_num))).trans hc.weak

lemma minimum_pool (j : b.BodyID) :
    4*log b.d^12 ≤ tau b.d * Body.weight b.d j.val := by
  have h := b.large
  have hh := three_lower h
  have hl := h.regular.pos
  have hs := hl.trans_le hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((b.expander j).lower h.regular) h.tau.1)
  have hm : 4*log b.d^12 ≤ L2 b.d^13 := by
    rw [show 13 = 12+1 by rfl,pow_succ' (L2 b.d) 12]
    exact mul_le_mul (by linarith only [h.regular.scale])
      (pow_le_pow_left₀ b.transfer.pos.le h.log _) (by positivity) hl.le
  refine hm.trans ?_
  rw [tau,div_mul_div_comm,one_mul,le_div_iff₀ (by positivity)]
  rw [mul_comm (L3 b.d ^ 8),← mul_assoc,← pow_add]
  exact (small_power h (by decide : (12+1+24)+8 ≤ 5000)).trans (four_le h)

end Setup

namespace Route

variable (r : Route z R)

lemma piece_sub (j : b.BodyID) (k : b.Ink i) : r.pool j k ⊆ (r.after k).edgeFinset := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ u v =>
    exact mem_edgeFinset.mpr (show (r.after k).Adj u v from
      Or.inr ⟨j,mem_univ _,Or.inr (mem_edgeFinset.mp he)⟩)

lemma piece_support (j : b.BodyID) (k : b.Ink i) :
    pathEnds (r.pool j k) ⊆ verts (c.T j).J := by
  intro v hv
  obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hh : (Ports.second r.replace j k).Adj x y := mem_edgeFinset.mp he
    have hc := (r.post.data j).pool (Ports.source r.replace j k hh).1
    rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hv) with rfl | rfl
    · exact mem_verts.mpr ⟨_,hc⟩
    · exact mem_verts.mpr ⟨_,hc.symm⟩

lemma relative_count (hs : Picked r) (g : Scale.Growth 60000000 b.d) (j : b.BodyID)
    (k : b.Ink i) : (1-iota b.w) * (tau b.d * Body.weight b.d j.val) ≤
      ((r.pool j k).card:ℝ) := by
  have hh := (abs_le.mp (r.pool_count hs.sums g j k)).1
  have ht := mul_le_mul_of_nonneg_right b.relative (mul_nonneg b.large.tau.1 (small.pos j))
  rw [div_mul_eq_mul_div,one_mul] at ht
  linarith only [hh,ht]

lemma pool_worth (hs : Picked r) (g : Scale.Growth 60000000 b.d) (j : b.BodyID)
    (k : b.Ink i) : tau b.d * Body.weight b.d j.val ≤ 2*((r.pool j k).card:ℝ) := by
  have ht := mul_le_mul_of_nonneg_right b.scales.iota_bound
    (mul_nonneg b.large.tau.1 (small.pos j))
  linarith only [ht,r.relative_count hs g j k,Nat.cast_nonneg (α := ℝ) (r.pool j k).card]

lemma pool_watch (hs : Picked r) (g : Scale.Growth 60000000 b.d) : Watch b.d 3 r.watched := by
  refine ⟨fun X hx => ?_,fun v => ?_⟩
  · rcases mem_union.mp hx with hx | hx
    · exact c.size hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    exact Clean.enough (r.completed k).two (r.piece_sub j k)
      (by linarith only [b.minimum_pool j,r.pool_worth hs g j k])
  · let U := univ.filter fun j => v ∈ verts (c.T j).J
    let B (j : b.BodyID) := univ.image fun k => pathEnds (r.pool j k)
    have he : r.watched.filter (fun X => v ∈ X) ⊆
        c.saved.filter (fun X => v ∈ X) ∪ U.biUnion B := by
      intro X hx
      obtain ⟨hx,hv⟩ := mem_filter.mp hx
      rcases mem_union.mp hx with hx | hx
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,hv⟩)
      obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
      refine mem_union_right _ (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,?_⟩,hx⟩)
      obtain ⟨k,_,rfl⟩ := mem_image.mp hx
      exact r.piece_support j k hv
    have hu : U.card ≤ b.d := by
      have hh := z.paid.inputs.overlap v
      exact Nat.cast_le.mp (hh.trans ((pow_le_pow_right₀ b.large.regular.one
        (by decide : 12 ≤ 5000)).trans (b.large.separate.trans (four_le b.large))))
    have hb (j) (_ : j ∈ U) : (B j).card ≤ b.d :=
      card_image_le.trans (by simpa [Setup.Ink] using b.stages i)
    refine (card_le_card he).trans ((card_union_le _ _).trans
      ((Nat.add_le_add (c.local_load v) ((card_biUnion_le_card_mul U B b.d hb).trans
        (Nat.mul_le_mul_right _ hu))).trans ?_))
    have ht := b.sampling.degree
    rw [pow_succ',sq,← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by nlinarith only [ht])

end Route
end LinearArboricity.Payment
