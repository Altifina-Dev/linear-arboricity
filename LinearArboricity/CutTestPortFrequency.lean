import LinearArboricity.CutTestPortPathRisk
import LinearArboricity.FamilyCases

/-!
For the exit tests two expanders are linked when a path has tokens
of both, in any one of the stage colors. This slightly denser graph
still obeys a useful bound on connected families through one token.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open LinearArboricity.Scale Body Fragments

variable {V Y I : Type*} [Fintype V] [Fintype I] [Fintype Y] {k d n : ℕ}
    {M : SimpleGraph V} {R : I → Fin k → Y → Finset V}
    {T : I → Payment.Task Y k} {q t : ℝ} {e : Sym2 V} {i : I}

noncomputable def owners (R : I → Fin k → Y → Finset V) (x : V) :=
  univ.filter fun i ↦ ∃ c v, x ∈ R i c v

noncomputable def reaches (M : SimpleGraph V) (R : I → Fin k → Y → Finset V) (i : I) :=
  M.edgeFinset.filter fun e ↦ ∃ x ∈ e, i ∈ owners R x

lemma Sites.one_owner (a : Sites M R) (x : V) : (owners R x).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨_,_,h⟩ := (mem_filter.mp hi).2
  obtain ⟨_,_,h'⟩ := (mem_filter.mp hj).2
  exact (a.unique _ _ _ _ _ _ _ h h').1

lemma Sites.few_owners (a : Sites M R) (e : Sym2 V) :
    (univ.filter fun i ↦ e ∈ reaches M R i).card ≤ 2 := by
  have hh : (univ.filter fun i ↦ e ∈ reaches M R i) ⊆ e.toFinset.biUnion (owners R) := by
    intro i hi
    obtain ⟨x,hx,he⟩ := (mem_filter.mp (mem_filter.mp hi).2).2
    exact mem_biUnion.mpr ⟨x,Sym2.mem_toFinset.mpr hx,he⟩
  refine (card_le_card hh).trans ((card_biUnion_le_card_mul _ _ 1
    (fun x _ ↦ a.one_owner x)).trans ?_)
  rw [mul_one,Sym2.card_toFinset]
  split <;> omega

set_option maxHeartbeats 450000 in
lemma Post.few_paths (b : Post T M R d q t) (s : StageSize d k q) (i : I) :
    (reaches M R i).card ≤ n0 d^3 := by
  let L := (univ : Finset (Fin k)) ×ˢ (verts (T i).J)
  let A (z : Fin k × Y) := R i z.1 z.2
  have hh : reaches M R i ⊆ (L.biUnion A).biUnion (fun x ↦ M.incidenceFinset x) := by
    intro e he
    obtain ⟨he,x,hx,hi⟩ := mem_filter.mp he
    obtain ⟨c,v,hv⟩ := (mem_filter.mp hi).2
    refine mem_biUnion.mpr ⟨x,mem_biUnion.mpr ⟨(c,v),mem_product.mpr ⟨mem_univ _,
      b.support_location i c v ⟨x,hv⟩⟩,hv⟩,?_⟩
    rw [incidenceFinset_eq_filter]
    exact mem_filter.mpr ⟨he,hx⟩
  have h₀ (x : V) : (M.incidenceFinset x).card ≤ 1 := by
    rw [card_incidenceFinset_eq_degree]
    exact b.mate x
  have hn : 2 ≤ n0 d := by
    exact_mod_cast (show (2:ℝ) ≤ n0 d by linarith only [s.large.bounds.large])
  refine (card_le_card hh).trans ((card_biUnion_le_card_mul _ _ 1 (fun x _ ↦ h₀ x)).trans ?_)
  rw [mul_one]
  refine (card_biUnion_le_card_mul L A 2 (fun z _ ↦ b.bound i z.1 z.2)).trans ?_
  rw [show L.card = k * (verts (T i).J).card by simp [L],pow_succ,sq]
  exact Nat.mul_le_mul (Nat.mul_le_mul (s.small.trans s.large.dom) (b.data i).expander.size) hn

lemma family_estimate (h : Pool.Large d) (hn : (n:ℝ) ≤ L2 d ^ 25) :
    ((2 * (n0 d ^ 3) ^ (1 + (3*n+1)*n) : ℕ) : ℝ) ≤ exp (√(d:ℝ)) := by
  have hh := size_exponent h hn
  have hm := h.regular.one
  have h₀ := h.bounds.large
  have h₁ : 0 < (n0 d:ℝ) := by linarith only [h₀]
  have h₂ : L2 d ^ 5000 ≤ √(d:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact (pow_le_pow_left₀ (by positivity) h.separate _).trans
      ((pow_le_pow_right₀ h.one (by decide : 2 ≤ 5000)).trans h.sizes.four_le)
  have he : 4 * L2 d ^ 4001 ≤ √(d:ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (show 4 ≤ L2 d by linarith only [h.regular.scale]) (by positivity)) ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ hm (by decide : 4001+1 ≤ 5000)).trans h₂
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_pow,← Real.log_le_log_iff (by positivity)
    (Real.exp_pos _),Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_exp]
  have hb : log 2 ≤ L2 d ^ 4001 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      one_le_pow₀ (n := 4001) hm]
  have hr := mul_le_mul hh h.regular.size (h.regular.pos.le.trans h.scale) (by positivity)
  rw [← pow_add] at hr
  norm_num only [Nat.cast_ofNat] at *
  linarith only [he,hb,hr]

end LinearArboricity.Cycles.StageRanks
