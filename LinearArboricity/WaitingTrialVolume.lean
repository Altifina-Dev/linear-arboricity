import LinearArboricity.WaitingTrialBranch

/-! A clean vertex is either end of a clean edge in the component.
The sparse activation assumption forces exponential growth toward
these vertices. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Transfer Sequence Directions Free.Slots Links

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {s t l n d K : ℕ}
    {x y z : V} {T A : Finset V} {S : Finset (Sym2 V)}

noncomputable def targets (H : SimpleGraph V) (S : Finset (Sym2 V)) :=
  (H.edgeFinset ∩ S).biUnion fun e => e.toFinset

lemma targets_size (H : SimpleGraph V) (S : Finset (Sym2 V)) :
    (targets H S).card ≤ (H.edgeFinset ∩ S).card * 2 := by
  refine card_biUnion_le.trans ?_
  have he (e : Sym2 V) : e.toFinset.card ≤ 2 := by
    rw [Sym2.card_toFinset]
    split <;> decide
  simpa using sum_le_sum (s := H.edgeFinset ∩ S) (fun e _ => he e)

lemma targets_near (h : Core H) (hg : Girth H (22*l)) (hl : 1 ≤ l)
    (hw : Windows H S l 10) : Near H H (targets H S) l := by
  rintro v ⟨u,hu⟩
  obtain ⟨z,_,p,hp,_,hq⟩ := h.far le_rfl hg (by omega : 2*l+2 ≤ 22*l) hu.symm
  let q := p.bypass
  have he : q.length = l := by
    have hh := hq (.cons hu.symm q)
    rw [Walk.length_cons] at hh
    exact le_antisymm (p.length_bypass_le.trans_eq hp) (by omega)
  have hh := hw q p.bypass_isPath he
  have hn : (q.edges.filter (· ∈ S)).length ≠ 0 := by omega
  obtain ⟨e,he'⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp (Nat.pos_of_ne_zero hn))
  obtain ⟨he',hs⟩ := List.mem_filter.mp he'
  induction e using Sym2.inductionOn with
  | _ y w =>
    have hy := q.fst_mem_support_of_mem_edges he'
    refine ⟨y,mem_biUnion.mpr ⟨s(y,w),mem_inter.mpr ⟨mem_edgeFinset.mpr
      (q.edges_subset_edgeSet he'),of_decide_eq_true hs⟩,by simp⟩,q.takeUntil y hy,?_⟩
    exact (q.length_takeUntil_le hy).trans_eq he

omit [Fintype V] in
lemma outside (h : Sparse G T l) (hsub : H ≤ G) (hl : 2 ≤ l)
    (p : H.Walk x y) (hp : p.IsPath) (he : p.length = 8*l) :
    4*l ≤ (p.support.toFinset \ T).card - 1 := by
  let Q : Sequence G := ⟨p.length,p.getVert,fun i hi => hsub (p.adj_getVert_succ hi),
    fun _ _ _ hi hj hh => hp.getVert_injOn hi.le hj hh⟩
  have ht := h Q he
  have hu : Q.inside.card = 8*l-1 := by
    have hi : Set.InjOn p.getVert ↑(Ioo 0 p.length) :=
      hp.getVert_injOn.mono (fun _ hh => (mem_Ioo.mp hh).2.le)
    rw [inside]
    change ((Ioo 0 p.length).image p.getVert).card = _
    rw [card_image_of_injOn hi,Nat.card_Ioo,he]
    omega
  have hv : Q.inside \ T ⊆ p.support.toFinset \ T := by
    refine sdiff_subset_sdiff ?_ Subset.rfl
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact List.mem_toFinset.mpr (p.getVert_mem_support _)
  have hh := card_sdiff_add_card_inter Q.inside T
  have := card_le_card hv
  omega

lemma many_targets (h : Core H) (hg : Girth H (22*l)) (hl : 2 ≤ l)
    (hw : Windows H S l 10) (hd : Branches H T) (ht : Sparse G T l)
    (hsub : H ≤ G) (he : H.Adj x y) :
    2^(4*l) ≤ (H.edgeFinset ∩ S).card * 2 := by
  obtain ⟨z,p,hp,hp',_,hh⟩ := grow h hg hd (targets_near h hg (by omega) hw)
    (by omega : 2*(10*l)+2 ≤ 22*l) (by omega : 2*l+8*l ≤ 10*l) he
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (outside ht hsub hl p hp hp')).trans
    (hh.trans ((card_le_card (filter_subset _ _)).trans (targets_size _ _)))

lemma mass (hd : Transfer.Large K d) :
    2*d^(r0*12) ≤ 2^(4*blockSize d 500) := by
  have hp : (0:ℝ) < d := hd.cover.pos
  have he : (2:ℝ)*d^(r0*12) ≤ 2^(4*blockSize d 500) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by norm_num)
      (by positivity),Real.log_pow,Real.log_pow]
    push_cast
    have ha := mul_le_mul_of_nonneg_right hd.control.2.2 hd.pos.le
    have hb := mul_le_mul_of_nonneg_right hd.log (sq_nonneg (log d))
    have hc := (log_cube hd).trans (blockSize_low hd (by decide : 1 ≤ 500))
    have hx := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    have hy := mul_le_mul_of_nonneg_left Trace.log_two
      (Nat.cast_nonneg (α := ℝ) (blockSize d 500))
    have hz := one_le_pow₀ hd.growth.log_degree.le (n := 2)
    linarith only [ha,hb,hc,hx,hy,hz]
  exact_mod_cast he

end LinearArboricity.Terminal.Project
