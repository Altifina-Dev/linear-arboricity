import LinearArboricity.PaymentBoardOrient

/-! Initial stability after refreshing signs. At most all blocked
kernel neighbors can lie on one copy, and each balanced copy has
at least one third of the original degree. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential Body

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

namespace First

variable {o : V → V → Bool}

lemma low_cost (b : Setup V) (i : b.Time) :
    L2 b.d^2/2 ≤ (b.ks.get i:ℝ) := by
  have hh := minimum_four b.large (Waiting.cost_lower b.schedule i)
  have he := (pow_le_pow_right₀ b.large.regular.one
    (by decide : 2 ≤ 5000)).trans (b.large.separate.trans hh)
  linarith only [he,sq_nonneg (L2 b.d)]

lemma low_copy (h : Even b i o) (x : Copy b.S) :
    1 ≤ kernelDegree b.S o b.H (kernel b i) x :=
  (one_le_pow₀ b.large.growth.log_degree.le).trans
    (low_space b.large b.transfer (low_cost b i) (kernel_low h x)).1

lemma copy_blocked (s : Position b i.val) (h : Even b i o) (x : Copy b.S) :
    ((obstructed (lifted b.S o b.H (kernel b i)) original s.X x).card:ℝ) ≤
      (4 * Waiting.iota b.w + Splitting.toll b.d (i.val+1)) *
        kernelDegree b.S o b.H (kernel b i) x := by
  have h1 := low_copy h x
  rcases x with ⟨x,j⟩
  have he : kernel b i ⊆ kernelSet b.H b.S := inter_subset_right
  have hb : (degIn (innerGraph b i) s.X x.val:ℝ) ≤
      Waiting.iota b.w * (innerGraph b i).degree x.val :=
    (s.neighbors i.isLt.le (some i) x.val).2.2
  rw [Coarse.block_piece he]
  have hs : ((Balance.piece ((innerGraph b i).neighborFinset x.val ∩ s.X)
      (o x.val) j).card:ℝ) ≤ degIn (innerGraph b i) s.X x.val :=
    Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  refine (hs.trans hb).trans ?_
  have hu : ((innerGraph b i).degree x.val:ℝ) ≤
      2 * kernelDegree b.S o b.H (kernel b i) (x,j) + 1 := by
    rw [Coarse.lift_piece he]
    exact_mod_cast h x.val j
  have hh := mul_le_mul_of_nonneg_left hu b.scales.iota_pos.le
  have hl := mul_le_mul_of_nonneg_left h1 b.scales.iota_pos.le
  have ht : 0 ≤ Splitting.toll b.d (i.val+1) := by unfold Splitting.toll; positivity
  linarith only [hh,hl,b.scales.iota_pos,mul_nonneg ht (zero_le_one.trans h1)]

lemma stable_kernel (s : Position b i.val) (h : Even b i o)
    (ho : DirectedSet (b.E i) o) (hq : Quota (b.E i) o (b.ks.get i)) :
    Steady b.G b.H s.M b.S s.X b.d (b.ks.get i) (i.val+1)
      (Splitting.target b.d) (4*Waiting.iota b.w) b.a o
      (edgeList (b.real i)) (kernel b i) := by
  obtain ⟨_,N,W,hb⟩ := branch b i
  have ht : kernel b i ⊆ edgeList (b.real i) := by
    rw [← real_kernel]
    exact inter_subset_left
  refine ⟨ht,hb.kernel,ho.sub (real_in b i),?_,?_,hb.allowed,kernel_low h,hb.orient,
    copy_blocked s h⟩
  · exact ⟨fun v j => (card_le_card (occupied_sub (real_in b i))).trans (hq.size _ _)⟩
  · intro e he hm
    exact unused (i := i) s e (ht he) (edgeSet_mono le_sup_right hm)

lemma bound_piece (s : Position b i.val) {E : Finset (Sym2 V)}
    (he : E ⊆ b.E i) :
    Bound b.H E s.X b.d (b.ks.get i) (i.val+1)
      (Waiting.iota b.w / Payment.sep b.w i.val) := by
  intro v
  have hh : degIn (portion b.H E) s.X v ≤ degIn (b.real i) s.X v := by
    refine card_le_card (inter_subset_inter ?_ (Subset.refl _))
    intro u hu
    have hu' := (mem_neighborFinset _ _ _).mp hu
    exact (mem_neighborFinset _ _ _).mpr ⟨hu'.1,he hu'.2⟩
  refine (Nat.cast_le.mpr hh).trans (((s.neighbors i.isLt.le (some i) v).1).trans ?_)
  change Waiting.iota b.w * b.ks.get i / Payment.sep b.w i.val ≤ _
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (by unfold Splitting.toll; positivity)) (Nat.cast_nonneg _)

lemma stable (s : Position b i.val) (h : Even b i o)
    (ho : DirectedSet (b.E i) o) (hq : Quota (b.E i) o (b.ks.get i)) :
    Stable b.G b.H (b.G \ (b.L₀ ⊔ b.M₀)) s.M b.S s.X b.d (b.ks.get i) (i.val+1)
      (Splitting.target b.d) (4*Waiting.iota b.w) (Waiting.iota b.w / Payment.sep b.w i.val)
      b.a b.rank o (edgeList (b.real i)) := by
  refine ⟨(real_in b i).trans (branch b i).1,real_sub b i,?_,
    bound_piece (i := i) s (inter_subset_left.trans (real_in b i)),
    bound_piece (i := i) s (sdiff_subset.trans (real_in b i)),?_⟩
  · rw [real_kernel]
    exact stable_kernel s h ho hq
  · intro x hx
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
      ((front b i).total inter_subset_right x hx)
    intro y hy
    obtain ⟨ha,hv⟩ := mem_filter.mp hy
    obtain ⟨ha,hu⟩ := mem_inter.mp ha
    have he := (mem_neighborFinset _ _ _).mp ha
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr
      ⟨he.1,real_in b i (mem_sdiff.mp he.2).1⟩,hu⟩,hv⟩

end First
end LinearArboricity.Channel
