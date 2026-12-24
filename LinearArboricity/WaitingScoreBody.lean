import LinearArboricity.WaitingScorePayment

/-! No separate input is needed for the sizes of the cost-two
hubs. Each vertex of an expander contributes at most four tags. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Fragments Links Scale Body

universe u

variable {V J W : Type u} [Fintype W] [Fintype J] [Fintype V]
    {I : Type*} [Fintype I] {tags : J → W → V → Finset I}
    {f z : I → Bool} {k d K : ℕ} {j : J} {task : J → Task V k}
    {q t : ℝ} {place : I → (W × V) × Bool}

omit [Fintype I] [Fintype W] in
lemma bundle_bound (h : Room tags task 2) (j : J) (i : W) :
    (bundle tags j i).card ≤ 4*(verts (task j).J).card := by
  have hh : bundle tags j i ⊆ (verts (task j).J).biUnion (tags j i) := by
    intro e he
    obtain ⟨v,hv⟩ := bundle_mem.mp he
    refine mem_biUnion.mpr ⟨v,?_,hv⟩
    by_contra hn
    rw [h.tags j i v hn] at hv
    contradiction
  refine ((card_le_card hh).trans card_biUnion_le).trans ?_
  have he (v) : (tags j i v).card ≤ 4 := by
    have hu := (single_le_sum (s := univ) (f := fun j => ((tags j i v).card:ℝ))
      (fun _ _ => by positivity) (mem_univ j)).trans (h.fits i v)
    norm_num at hu
    exact hu
  exact (sum_le_sum (s := verts (task j).J) (fun v _ => he v)).trans_eq (by simp [mul_comm])

omit [Fintype J] in
lemma nominal_capacity {L : SimpleGraph V} (h : Body.Expander L d)
    (hd : Transfer.Large K d) (hb : Body.Ready d) :
    4*((verts L).card:ℝ) + 2 ≤ 2*((d:ℝ)*Body.weight d L) := by
  have hu := (div_le_iff₀ (pow_pos hb.pos _)).mp (h.weight_le hb)
  have he : 4*L2 d^12 ≤ d := by
    refine le_trans ?_ (power_bound hd (by decide : 13 ≤ 1000))
    linarith only [scale_gap hd (by decide : 12 < 13),pow_nonneg hb.pos.le 12]
  have hw : 0 ≤ Body.weight d L :=
    (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hb.pos.le _)).trans (h.weight_le hb)
  have ht : 1 ≤ ((verts L).card:ℝ) := by exact_mod_cast card_pos.mpr h.ne
  linarith only [hu,ht,mul_le_mul_of_nonneg_right he hw]

noncomputable def nominal (task : J → Task V k) (d : ℕ) (j : J) :=
  (d:ℝ)*Body.weight d (task j).J

def isLarge (task : J → Task V k) (d : ℕ) (j : J) := ¬ (task j).Small d

theorem limits_of_room (hd : Transfer.Large K d) (hk : Transfer.r0*12+6 ≤ K)
    (h : Room tags task 2) (hs : Subjects task d q t) (hu : Distinct tags)
    (hw : Fintype.card W ≤ k) (place : I → (W × V) × Bool) (f : I → Bool) :
    Limits (prepare tags (isLarge task d) place f) Prod.fst (nominal task d) k K d := by
  have he (j) := nominal_capacity (hs.sites j).expander hd hs.large.regular
  have hn := (powers hd hk).1
  have hp := hd.cover.degree
  have hd' : 2 ≤ d^K := by have := (powers hd hk).2.2.1; omega
  have hz (j) : 1 ≤ nominal task d j := by
    unfold nominal
    linarith only [he j,Nat.cast_nonneg (α := ℝ) (verts (task j).J).card]
  apply prepare_limits hu hw hz hd'
  · intro j hj i
    have ht : (verts (task j).J).card ≤ d^3 := not_not.mp hj
    have hf := (powers hd hk).2.1
    have hg := bundle_bound h j i
    omega
  · intro j _ i
    have ht : ((bundle tags j i).card:ℝ) ≤ 4*((verts (task j).J).card:ℝ) := by
      exact_mod_cast bundle_bound h j i
    exact (add_le_add ht le_rfl).trans (he j)

end LinearArboricity.Terminal.Project
