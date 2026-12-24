import LinearArboricity.FullLineMiddle

/-! Enter the three prescribed rounds with at most two sockets of
each class and at most two at each vertex. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Sockets.Line
open Channel
open Payment Fragments Scale Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

variable {σ : Spec V} {u₀ : Dir V} {S : Bag V} {R : I → Bag V} {δ : ℝ}

open Separation

theorem quota (b : Setup V) (i : b.Time)
    (hδ : δ * Payment.sep b.w i.val ≤ 1/2)
    {l : ℕ} (he : 2^l * Payment.sep b.w i.val = Splitting.target b.d) :
    δ * Splitting.target b.d + 8 ≤ (2^l : ℕ) := by
  have hh : 16 ≤ (2^l : ℕ) := by
    have hl := (cycle_cost b).2.2
    have ht := sep_small b i
    rw [← he,Nat.cast_mul] at hl
    have hp : (16 : ℝ) ≤ log b.d := by linarith only [b.transfer.log]
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_ofNat]
    apply le_of_mul_le_mul_right _ b.transfer.pos
    exact (mul_le_mul_of_nonneg_right hp b.transfer.pos.le).trans
      ((le_of_eq (pow_two _).symm).trans
      (hl.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))))
  rw [← he,Nat.cast_mul]
  have hu : (16 : ℝ) ≤ (2^l : ℕ) := by exact_mod_cast hh
  linarith only [hu,mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg (α := ℝ) (2^l:ℕ))]

theorem Broad.narrow {p : Board b i s A D n k r y I U}
    (sock : Broad σ u₀ S R p δ) {m : ℕ} (hm : δ*k+8 ≤ m) :
    Narrow σ u₀ S R p m := by
  refine ⟨sock.toCarried,fun j v a => ?_,fun j c a => ?_⟩
  · exact (card_le_card (filter_subset _ _)).trans
      (Nat.cast_le.mp (((sock.size j).site v).trans hm))
  · exact (card_le_card (filter_subset _ _)).trans
      (Nat.cast_le.mp (((sock.size j).cls c).trans hm))

theorem Broad.reach (h : Course b i s A D n)
    {p : Board b i s A D n (b.ks.get i) 0 0 I U} (sock : Broad σ u₀ S R p δ)
    (hδ : δ * Payment.sep b.w i.val ≤ 1/2) (b₀ : Sharp p) (a : High p) :
    ∃ (r y : ℕ) (J : Type u) (_ : Fintype J)
      (p' : Board b i s A D n (Payment.sep b.w i.val) r y J U) (F' : J → SimpleGraph V),
      ∃ R', Narrow σ u₀ S R' p' 1 ∧ Sharp p' ∧ Middle p' F' 1 ∧ 2^r*Payment.sep b.w i.val = b.ks.get i ∧ y ≤ r := by
  obtain ⟨u,hu⟩ := cost_ratio b i
  have ht := target_size b.d
  have hh : Payment.sep b.w i.val ≤ Splitting.target b.d := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact (sep_small b i).trans ((le_self_pow₀ b.large.sizes.log_degree.le
      (show 2 ≠ 0 by decide)).trans (cycle_cost b).2.2)
  obtain ⟨v,hv⟩ := power_ratio (Payment.dyadic _ _) ht.1 hh
  obtain ⟨J,inst,z,R₀,s₀,h',hz⟩ := sock.run h b₀ a le_rfl hu
  obtain ⟨F,hF⟩ := hz.middle hu hv
  obtain ⟨J',inst',p',F',R',s',hh',hm⟩ :=
    (s₀.narrow (quota b i hδ hv)).middle_run h h' hF hu hv.symm
  exact ⟨u+v,u,J',inst',p',F',R',s',hh',hm,by rw [pow_add,mul_assoc,hv,hu],by omega⟩


end LinearArboricity.Sockets.Line
