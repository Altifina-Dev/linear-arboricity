import LinearArboricity.LocalBatch

/-! All vector tests of one cut matrix. The number of test vectors
depends on the scale. Their total fee is bounded by the geometric
sum from §3.6. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Sampling LocalLemma Cut

universe u

variable {W U : Type u} [Fintype W] [Fintype U] {V : Type*} [Fintype V]
    {M : U → V → ℝ} {k r t b D : ℝ} {m : U → W → ℕ} {c : U → W → ℝ}
    {X : W → Prop}

noncomputable def cutBatch (h : Bounds M r t) (a : Data m c k b)
    (hr : 36 ≤ r) (hk : 1 ≤ k) (hb : b ≤ r^8) (n : ℕ)
    (hd : 0 ≤ D) (hx : ∀ u w, 0 < m u w → X w)
    (hrow : ∀ l : ℕ, 0 < l → testWeight r t l ≤
      exp (-(1+2*(2*(r*l*√t)*(2*k))*D))) :
    LocalBatch (fun _ : W => coin (1/2)) (fun x => Tests M r t n (inc c k x))
      (exp (-(√t/(2*r^22)))) D X := by
  let L := Σ i : ↥(range n), ↥(vectors M t (i.val+1))
  let j (i : L) := i.1.val + 1
  let g (i : L) := i.2.val
  let Y (i : L) := univ.filter (fun v => g i v ≠ 0)
  have hh (i : L) : TagTest.Vector (Y i) (g i) (r*j i*√t) 3 := by
    obtain ⟨hl,hu⟩ := h.vector_bounds i.2.property
    refine ⟨hu.trans_eq (by unfold j; ring),?_,?_⟩
    · intro u _
      exact (abs_of_nonneg (hl u).1).trans_le (hl u).2
    · intro u hu
      exact of_not_not fun h' => hu (mem_filter.mpr ⟨mem_univ _,h'⟩)
  refine ⟨L,fun i => inputs m (Y i),
    fun i x => Failed r t (j i) (g i) (inc c k x),fun i => testWeight r t (j i),
    ?_,?_,fun i => tag_test h a hr hk hb i.2.property,
    fun _ => (testWeight_pos _ _ _).le,?_,?_,?_⟩
  · intro i w hw
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hw
    exact hx _ _ (mem_filter.mp hv).2
  · intro i x y he
    have hu := a.read (hh i) x y he
    dsimp only at hu
    dsimp only [Failed]
    rw [hu]
  · intro i
    refine (hrow (j i) (Nat.succ_pos _)).trans (exp_le_exp.mpr ?_)
    have hu := a.input_card (hh i)
    gcongr
  · rw [Fintype.sum_sigma]
    apply le_trans _ (h.weight_sum n)
    rw [← sum_attach (range n)]
    apply sum_le_sum
    intro l _
    rw [← sum_attach (vectors M t (l.val+1))]
    exact le_rfl
  · intro x hall l hl hn g hg
    cases l with
    | zero => omega
    | succ l =>
      exact le_of_not_gt (hall ⟨⟨l,mem_range.mpr hn⟩,⟨g,hg⟩⟩)

end LinearArboricity.Fragments
