import LinearArboricity.FullPrimeContext

/-! The initial potential is evaluated at six times the auxiliary
degree. This absorbs the loss in converting an arbitrary bounded
orientation of every ball to a degeneracy order. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Splitting Potential Scale Terminal

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m : ℕ}
    {G H L M T U F : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η : ℝ} {o : V → V → Bool}

lemma local_thin (h : LocalOrder G H p a) (x : V) :
    Thin H x (Free.girth p) (6*p) (L2 p) := by
  intro W hw hn
  have hs : W ⊆ Body.ball H x (Body.radius (p-2)) := by
    intro v hv
    obtain ⟨_,q,hq⟩ := mem_filter.mp (hw hv)
    exact mem_filter.mpr ⟨mem_univ _,q,hq.trans h.girth⟩
  obtain ⟨y,hy,hmin⟩ := exists_min_image W (a x) hn
  refine ⟨y,hy,?_⟩
  have hu : H.neighborFinset y ∩ W ⊆ ahead H (Body.ball H x (Body.radius (p-2))) (a x) y := by
    intro z hz
    obtain ⟨ha,hz⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨ha,hs hz⟩,lt_of_le_of_ne (hmin z hz)
      (fun he => ((mem_neighborFinset _ _ _).mp ha).ne
        (h.distinct x _ (hs hy) _ (hs hz) he))⟩
  exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card hu)) (h.few x y (hs hy))

lemma local_first (h : LocalOrder G H p a) (hp : Pool.Large p) (hd : Transfer.Large r p)
    (hk : p ≤ 16*k) (hm : 0 < (m:ℝ)) (hu : (m:ℝ) ≤ L2 p^2) :
    Allowed H H.edgeFinset p (Free.girth p) 0 m k := by
  have hg (x) : (H.degree x : ℝ) ≤ 6*p :=
    (Nat.cast_le.mpr ((degree_le_of_le h.sub).trans (h.degree x))).trans
      (by linarith only [hp.regular.dpos])
  have hw : 6*(p:ℝ) ≤ k*L2 p := by
    have hh : (p:ℝ) ≤ 16*k := by exact_mod_cast hk
    linarith only [hh,mul_le_mul_of_nonneg_left (hd.log.trans hp.log) (Nat.cast_nonneg (α := ℝ) k),
      Nat.cast_nonneg (α := ℝ) k]
  have hv : 0 < 6*(p:ℝ) := by have := hp.regular.dpos; positivity
  have hz := (div_pos hv hp.regular.pos).trans_le ((div_le_iff₀ hp.regular.pos).mpr hw)
  have he : sigma p 0 m k ≤ 2*L2 p^3/(6*p) := by
    rw [sigma,pow_zero,one_mul,div_le_div_iff₀ hz hv]
    linarith only [mul_le_mul_of_nonneg_right hu hv.le,
      mul_le_mul_of_nonneg_left hw (sq_nonneg (L2 p))]
  intro y
  simpa only [beta,Nat.cast_zero,mul_zero,zero_mul,add_zero,initialBound] using
    initial hv (by linarith only [hp.regular.scale] : 4 ≤ L2 p)
      hg (local_thin h y) (excess_pos hp.growth) (Potential.scale hp.costs)
      (sigma_pos p 0 hm hz) he H.edgeFinset

lemma Context.nonneg (h : Context G H L M X A μ N d p k η a) (hd : Transfer.Large r p) :
    0 ≤ η := by
  have := hd.pos
  exact (by positivity : 0 ≤ 1 / (log p)^((1:ℝ)/16)).trans h.lower

lemma Context.initial_rows (h : Context G H L M X A μ N d p k η a)
    (hp : Pool.Large p) (hd : Transfer.Large r p) (j : V × V) :
    ((rows H H (p-2) a H.edgeFinset j).card:ℝ) ≤ outBound p 0 (16*k) := by
  have hu : rows H H (p-2) a H.edgeFinset j ⊆ outs H H (p-2) a j := by
    letI : DecidableEq (Sym2 V) := rankDec
    exact inter_subset_left
  refine (Nat.cast_le.mpr (card_le_card hu)).trans ?_
  have hw := hp.regular.pos
  have hk : (p:ℝ) ≤ 16*k := by exact_mod_cast h.low
  rw [outBound,toll,Nat.cast_zero,zero_mul,add_zero,one_mul]
  have hv := hd.pos
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  unfold outs
  split_ifs with hy
  · exact (Nat.cast_le.mpr card_image_le).trans ((h.ranks.few _ _ hy).le.trans
      (div_le_div_of_nonneg_right (by linarith only [hk,hp.regular.dpos]) (by positivity)))
  · rw [card_empty,Nat.cast_zero]
    positivity

end LinearArboricity.Payment.Prime
