import LinearArboricity.PrimePieces
import LinearArboricity.PaymentFraction

/-!
For the primed case the ball for counting witnesses fits inside
the ball already oriented for transfer. Vacancies supply exactly
the missing positions in the copy graph.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Splitting Potential Scale Terminal

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m : ℕ}
    {G H L M T U F : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η : ℝ} {o : V → V → Bool}

lemma shorter (h : Pool.Large p) : Free.girth p ≤ Potential.girth p := by
  apply Nat.ceil_mono
  have hh : log p ^ 30 ≤ L2 p :=
    (pow_le_pow_right₀ h.growth.log_degree.le (by decide : 30 ≤ 33)).trans h.growth.log_le
  exact hh.trans (by simpa using pow_le_pow_right₀ h.regular.one (by decide : 1 ≤ 1000))

lemma fits (h : Transfer.Large r p) : 2*Free.girth p ≤ Body.radius p := by
  have ht := Nat.ceil_lt_add_one (pow_nonneg h.pos.le 30)
  have he : (2:ℝ)*⌈log p^30⌉₊ ≤ log p ^ 32 := by
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith only [h.log] : 1 ≤ log p)
      (by decide : 31 ≤ 32))
    rw [pow_succ' (log p) 30]
    linarith only [ht,mul_le_mul_of_nonneg_right h.log (pow_nonneg h.pos.le 30),
      one_le_pow₀ (by linarith only [h.log] : 1 ≤ log p) (n := 30)]
  exact_mod_cast he.trans (Nat.le_ceil _)

lemma ranks_thin (h : Ranks G H p a) (hp : Pool.Large p) (hd : Transfer.Large r p) (x : V) :
    Thin H x (Free.girth p) p (L2 p) := by
  intro W hw hn
  have hs : W ⊆ Body.ball G x (Body.radius p) := by
    intro v hv
    obtain ⟨_,q,hq⟩ := mem_filter.mp (hw hv)
    exact mem_filter.mpr ⟨mem_univ _,q.mapLe h.sub,by simpa using hq.trans (fits hd)⟩
  obtain ⟨y,hy,hmin⟩ := exists_min_image W (a x) hn
  refine ⟨y,hy,?_⟩
  have hu : H.neighborFinset y ∩ W ⊆ ahead H (Body.ball G x (Body.radius p)) (a x) y := by
    intro z hz
    obtain ⟨ha,hz⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨ha,hs hz⟩,lt_of_le_of_ne (hmin z hz)
      (fun he => ((mem_neighborFinset _ _ _).mp ha).ne
        (h.distinct x _ (hs hy) _ (hs hz) he))⟩
  refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card hu)) ((h.few x y (hs hy)).trans_le ?_)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hp.regular.pos _)
    (pow_le_pow_right₀ hp.regular.one (by decide : 10 ≤ 11))

lemma first_allowed (h : Ranks G H p a) (hp : Pool.Large p) (hd : Transfer.Large r p)
    (hk : p ≤ 8*k) (hm : 0 < (m:ℝ)) (hu : (m:ℝ) ≤ L2 p^2) :
    Allowed H H.edgeFinset p (Free.girth p) 0 m k := by
  have hg (x) : (H.degree x : ℝ) ≤ p :=
    Nat.cast_le.mpr ((degree_le_of_le h.sub).trans (h.degree x))
  have hs : (p:ℝ) / L2 p ≤ k := by
    rw [div_le_iff₀ hp.regular.pos]
    exact (by exact_mod_cast hk : (p:ℝ) ≤ 8*k).trans (by
      linarith only [mul_le_mul_of_nonneg_right hp.regular.scale (Nat.cast_nonneg (α := ℝ) k)])
  have hz := (div_pos hp.regular.dpos hp.regular.pos).trans_le hs
  intro y
  simpa only [beta,Nat.cast_zero,mul_zero,zero_mul,add_zero,initialBound] using
    initial hp.regular.dpos (by linarith only [hp.regular.scale] : 4 ≤ L2 p)
      hg (ranks_thin h hp hd y) (excess_pos hp.growth) (Potential.scale hp.costs)
      (sigma_pos p 0 hm hz) (sigma_first p hu hs hp.regular.dpos) H.edgeFinset

noncomputable def blockedBound (η : ℝ) (p l : ℕ) := 8*η + toll p l

structure Guard (G H F : SimpleGraph V) (Y : Finset V) (a : V → V → ℕ)
    (o : V → V → Bool) (η : ℝ) (p k m l : ℕ) : Prop where
  directed : DirectedSet F.edgeFinset o
  quota : Quota F.edgeFinset o k
  allowed : Allowed H F.edgeFinset p (Free.girth p) l m k
  orient : ∀ i, ((rows G H p a F.edgeFinset i).card:ℝ) ≤ outBound p l k
  neighbors : ∀ i, ((obstructed (lifted univ o H F.edgeFinset) original Y i).card:ℝ) ≤
    blockedBound η p l * k

lemma Input.nonneg (h : Input G H L M X A μ N d p k η a) (hd : Transfer.Large r p) :
    0 ≤ η := by
  have := hd.pos
  exact (by positivity : 0 ≤ 1 / (log p)^((1:ℝ)/16)).trans h.lower

lemma Input.guard (h : Input G H L M X A μ N d p k η a)
    (hp : Pool.Large p) (hd : Transfer.Large r p) (hm : 0 < (m:ℝ)) (hu : (m:ℝ) ≤ L2 p^2) :
    ∃ o, Guard G H H X a o η p k m 0 := by
  obtain ⟨o,ho,hq⟩ := orient h.degree
  have hk : (p:ℝ) ≤ 8*k := by exact_mod_cast h.low
  refine ⟨o,ho,hq,first_allowed h.ranks hp hd h.low hm hu,?_,?_⟩
  · intro j
    letI : DecidableEq (Sym2 V) := rankDec
    refine (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans
      ((h.ranks.size j).trans ?_)
    rw [outBound,toll,Nat.cast_zero,zero_mul,add_zero,one_mul]
    have := hd.pos
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hp.regular.pos _)
      (pow_le_pow_right₀ hp.regular.one (by decide : 10 ≤ 11))).trans
      (div_le_div_of_nonneg_right hk (pow_nonneg hp.regular.pos.le _))
  · intro i
    have hh := (lift_projection o (all_kernel (le_refl H))).obstacles (le_refl H) X i
    refine (Nat.cast_le.mpr hh).trans ((h.blocked _).trans ?_)
    rw [blockedBound,toll,Nat.cast_zero,zero_mul,add_zero]
    linarith only [mul_le_mul_of_nonneg_left hk (h.nonneg hd)]

end LinearArboricity.Payment.Prime
