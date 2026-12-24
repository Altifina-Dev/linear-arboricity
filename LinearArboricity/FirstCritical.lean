import LinearArboricity.Scarce

/-! Initial critical sets on a board of cycle cost. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

open Separation

theorem deg_parts (H : SimpleGraph V) (E T : Finset (Sym2 V)) (X : Finset V) (x : V) :
    degIn (portion H T) X x ≤ degIn (portion H E) X x + degIn (portion H (T \ E)) X x := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro v hv
  obtain ⟨ha,hv⟩ := mem_inter.mp hv
  have hh := (mem_neighborFinset _ _ _).mp ha
  by_cases he : s(x,v) ∈ E
  · exact mem_union_left _ (mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ⟨hh.1,he⟩,hv⟩)
  · exact mem_union_right _ (mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr
      ⟨hh.1,mem_sdiff.mpr ⟨hh.2,he⟩⟩,hv⟩)

theorem High.critical {p : Board b i s A D n (Splitting.target b.d) r r I U}
    (a : High p) (he : 2^r*Splitting.target b.d = b.ks.get i) (j : I) (x : V) :
    (Separation.critical (portion b.H (p.T j)) (portion b.H (p.T j ∩ kernelSet b.H b.S))
      b.S p.X b.rank (girth b.d) x).card * Payment.sep b.w i.val ≤ Splitting.target b.d := by
  obtain ⟨_,_,hj,_⟩ := stages_depth he (target_size _).1.pos
  have hu := (stages_toll hj i).1
  let G := portion b.H (p.T j)
  let t := if x ∈ b.S then 0 else (ahead G univ b.rank x).card
  have ht : (t:ℝ) ≤ 3/L2 b.d*Splitting.target b.d + 16 := by
    unfold t
    split
    · have hh := b.large.regular.pos
      rw [Nat.cast_zero]
      positivity
    · exact (a j).front.total (a j).main.kernel x ‹_›
  have hc := critical_bound b.transfer (depth_ok b.transfer hj)
    (cycle_cost b).1 (a j).main.allowed
    (portion_sub b.H (p.T j ∩ kernelSet b.H b.S))
    (by rintro ⟨x,y⟩ h; exact (show (portion b.H _).Adj x y from h).2)
    (U := b.S) (r := b.rank) (G := G) (x := x)
    (t := t) (fun hh => le_of_eq (if_neg hh).symm) p.X
  have hb : (degIn G p.X x:ℝ) ≤
      4 * (Waiting.iota b.w / Payment.sep b.w i.val) * Splitting.target b.d := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr
      (deg_parts b.H (p.T j ∩ kernelSet b.H b.S) (p.T j) p.X x)
    rw [Nat.cast_add] at hh
    unfold G
    linarith only [hh,(a j).inner x,(a j).outer x,
      mul_le_mul_of_nonneg_right hu (cycle_cost b).1.le]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) (sparse_scale b i)
  apply le_trans (Nat.cast_le.mpr hc.le)
  push_cast
  exact add_le_add (add_le_add_right ht _) hb

end LinearArboricity.Channel
