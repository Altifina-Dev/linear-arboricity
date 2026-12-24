import LinearArboricity.WaitingReserveNear

/-! The two incidence bounds for reserved families. This applies both
to the pre-activation supports and to every later sample. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Fragments Links Scale Body Scores

universe u

variable {V J W : Type u} [Fintype W] [Fintype J] [Fintype V]
    {G : SimpleGraph V} {k d K : ℕ} {task : J → Task V k} {limit q t : ℝ}

noncomputable def grounds (task : J → Task V k) (B : Finset J) :=
  B.biUnion fun j => verts (task j).J

lemma grounds_size {B : Finset J} (h : Subjects task d q t)
    (ht : qualify G task d limit B) (hl : limit ≤ 2*d) :
    ((grounds task B).card:ℝ) ≤ 2*L2 d^12*d := by
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  have he (j) (_ : j ∈ B) :
      ((verts (task j).J).card:ℝ) ≤ weight d (task j).J * L2 d ^ 12 :=
    (div_le_iff₀ (pow_pos h.large.regular.pos _)).mp
      ((h.sites j).expander.weight_le h.large.regular)
  refine (sum_le_sum he).trans ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (ht.2.1.trans hl)
    (pow_nonneg h.large.regular.pos.le _)).trans_eq (by ring)

lemma frequency_bound (h : Pool.Large d) (hd : Transfer.Large K d)
    (hk : Transfer.r0*12+6 ≤ K) :
    ((n0 d * frequency d:ℕ):ℝ) ≤ exp (Scores.unit d) :=
  qualify_bound h hd hk (Nat.floor_le (pow_nonneg h.regular.pos.le _))

lemma query_rows (h : Subjects task d q t) (hd : Transfer.Large K d)
    (hk : Transfer.r0*12+6 ≤ K) (hg : ∀ v, G.degree v ≤ d)
    (hw : Fintype.card W ≤ d) (hl : limit ≤ 2*d) (j : J) :
    ((univ.filter fun a : Query W G task d limit => j ∈ selected a).card:ℝ) ≤ exp (Scores.unit d) := by
  have he : 1 ≤ n0 d := by exact_mod_cast (show (1:ℝ) ≤ n0 d by linarith only [h.large.bounds.large])
  exact (Nat.cast_le.mpr ((query_count h hd hg hw hl j).trans
    (Nat.le_mul_of_pos_left _ he))).trans (frequency_bound h.large hd hk)

lemma query_column {E : Type*} (h : Subjects task d q t) (hd : Transfer.Large K d)
    (hk : Transfer.r0*12+6 ≤ K) (hg : ∀ v, G.degree v ≤ d)
    (hw : Fintype.card W ≤ d) (hl : limit ≤ 2*d)
    (sample : Query W G task d limit → Finset E) (x : E) (v : V)
    (hv : ∀ a, x ∈ sample a → v ∈ grounds task (selected a)) :
    Project.column sample x ≤ exp (Scores.unit d) := by
  let T := univ.filter fun j => v ∈ verts (task j).J
  let U (j) := univ.filter fun a : Query W G task d limit => j ∈ selected a
  have he : (univ.filter fun a => x ∈ sample a) ⊆ T.biUnion U := by
    intro a ha
    obtain ⟨j,hj,hv⟩ := mem_biUnion.mp (hv a (mem_filter.mp ha).2)
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hv⟩,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hc : (T.biUnion U).card ≤ n0 d * frequency d :=
    (card_biUnion_le_card_mul _ _ (frequency d)
      (fun j _ => query_count h hd hg hw hl j)).trans (Nat.mul_le_mul_right _ (h.overlap v))
  exact (Nat.cast_le.mpr ((card_le_card he).trans hc)).trans (frequency_bound h.large hd hk)

end LinearArboricity.Terminal.Project
