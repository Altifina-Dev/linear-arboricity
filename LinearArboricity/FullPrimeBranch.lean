import LinearArboricity.FullPrimePieces

/-! Blocked proportions in the packet induction are relative to the
remaining places after sockets are counted. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime.Marked

open Splitting Potential Scale Terminal Sockets

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m n : ℕ}
    {G H L M T U : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η s : ℝ} {o : V → V → Bool}
    {σ : Spec V} {S : Bag V} {w z : Dir V}

variable {F : SimpleGraph V}

structure Guard (σ : Spec V) (S : Bag V) (w : Dir V) (G H F : SimpleGraph V) (Y : Finset V) (a : V → V → ℕ)
    (o : V → V → Bool) (η : ℝ) (p k m l : ℕ) : Prop where
  directed : DirectedSet F.edgeFinset o
  quota : Seats σ S w F.edgeFinset o k
  allowed : Allowed H F.edgeFinset p (Free.girth p) l m k
  orient : ∀ i, ((rows G H p a F.edgeFinset i).card:ℝ) ≤ outBound p l k
  small : Small σ S (8*η*k+100)
  neighbors : ∀ i, ((obstructed (lifted univ o H F.edgeFinset) original Y i).card:ℝ) ≤
    blockedBound (2*η) p l * free σ S w k i


lemma Guard.plain (h : Guard σ S w G H F Y a o η p k m l)
    (hb : 0 ≤ blockedBound (2*η) p l) :
    Prime.Guard G H F Y a o (2*η) p k m l := by
  refine ⟨h.directed,h.quota.quota,h.allowed,h.orient,fun i => (h.neighbors i).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) hb

lemma half (hp : Pool.Large p) (hd : Transfer.Large r p)
    (hk : L2 p^2/2 ≤ k) (hm : Small σ S (8*η*k+100))
    (he : 8*η ≤ 1/4) (w : Dir V) (i : Copies V) :
    (k:ℝ)/2 ≤ free σ S w k i := by
  have hh : 1000 ≤ L2 p := hd.log.trans
    ((by simpa using pow_le_pow_right₀ hp.sizes.log_degree.le (by decide : 1 ≤ 5000) :
      log p ≤ log p ^ 5000).trans hp.sizes.log_le)
  have hc : ((atRow σ S w (original i) i.2).card : ℝ) ≤ 8*η*k+100 :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (hm.site _)
  unfold free
  nlinarith only [hc,hk,hh,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) k)]

lemma Guard.low (h : Guard σ S w G H F Y a o η p k m l)
    (hp : Pool.Large p) (hd : Transfer.Large r p) (hk : L2 p^2/2 ≤ k)
    (he : 8*η ≤ 1/4) (i : Copies V) :
    (k:ℝ)/(4*L2 p)-8 ≤ free σ S w k i := by
  refine le_trans ?_ (half hp hd hk h.small he w i)
  exact (sub_le_self _ (by norm_num)).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num)
      (by linarith only [hp.regular.one]))

omit [Fintype V] in
lemma small_step (h : Small σ S (8*η*(2*k:ℕ)+100)) (hz : Evenly σ S w (1/2) z)
    (j : Bool) : Small σ (Balance.piece S z j) (8*η*k+100) := by
  have hh := hz.small h (by norm_num) j
  rw [halves] at hh
  have ht : 1/2*(8*η*(2*k:ℕ)+100) + 2 ≤ 8*η*k+100 := by push_cast; linarith
  exact ⟨fun v => (hh.site v).trans ht,fun c => (hh.cls c).trans ht⟩

lemma free_step (hz : Evenly σ S w (1/2) z) (j : Bool) (k : ℕ) (i : Copies V) :
    share (1/2) j * free σ S w (2*k) i - 2 ≤ free σ (Balance.piece S z j) w k i := by
  have hh := (abs_lt.mp (hz.site (original i) i.2 j)).2
  rw [Balance.target_const (α := 1/2) (fun _ _ => rfl)] at hh
  rw [free,free,atRow_piece]
  push_cast
  linarith only [hh,show (k : ℝ) = share (1/2) j * (2*k) by rw [halves]; ring]

lemma Guard.active (h : Guard σ S w G H F Y a o η p k m l)
    (he' : 8*η ≤ 1/4) (hp : Pool.Large p) (hd : Transfer.Large r p)
    (hj : (l:ℝ) ≤ 10*log p) (hk : L2 p^2/2 ≤ k) (hu : k ≤ p)
    (hs : F ≤ H) (ho : ∀ e ∈ F.edgeSet, e ∉ M.edgeSet)
    (hb : blockedBound (2*η) p l ≤ 1/64) :
    Active G H M p a Y (Free.girth p) l m k (packet σ S w H F o k) := by
  refine ⟨?_,h.allowed,fun _ he => ho _ (mem_edgeFinset.mp he)⟩
  change Space G H p a F.edgeFinset (lifted univ o H F.edgeFinset) original Y (free σ S w k)
  refine ⟨lift_projection o (all_kernel hs),
    fun i => (low_space hp hd hk (h.low hp hd hk he' i)).1,?_,fun _ =>
      (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr hu),?_,?_⟩
  · intro i
    change kernelDegree univ o H F.edgeFinset i ≤ free σ S w k i
    rw [← kernel_card (all_kernel hs) h.directed]
    exact h.quota.room _ (Subset.refl _) _ _
  · intro i
    refine (h.neighbors i).trans ?_
    rw [div_eq_mul_one_div,mul_comm (free σ S w k i)]
    exact mul_le_mul_of_nonneg_right hb ((by positivity : 0 ≤ (k:ℝ)/2).trans (half hp hd hk h.small he' w i))
  · intro x i
    exact (h.orient _).trans (out_space hp hd hj hk (h.low hp hd hk he' i))

lemma Guard.step {C : SimpleGraph V} {j : Bool}
    (h : Guard σ S w G H F X a o η p (2*k) m l)
    (he' : 8*η ≤ 1/4) (hp : Pool.Large p) (hd : Transfer.Large r p)
    (hj : (l:ℝ) ≤ 10*log p) (hk : L2 p^2/2 ≤ (2*k:ℕ))
    (hs : F ≤ H) (hr : H ≤ G) (ht : ∀ v, degIn G Y v ≤ 4)
    (hb : 0 ≤ blockedBound (2*η) p l) (hu : blockedBound (2*η) p l ≤ 1)
    (hc : C ≤ F) (hz : Evenly σ S w (1/2) z)
    (hq : Seats σ (Balance.piece S z j) w C.edgeFinset o k)
    (ha : Preserved G H p a F.edgeFinset (lifted univ o H F.edgeFinset)
      original X (free σ S w (2*k)) (Free.girth p) l m (2*k : ℕ) (1/2) C.edgeFinset j) :
    Guard σ (Balance.piece S z j) w G H C (X ∪ Y) a o η p k m (l+1) := by
  have hh : (k : ℝ) = share (1/2) j * ((2*k:ℕ):ℝ) := by rw [halves]; push_cast; ring
  have he : C.edgeFinset ⊆ F.edgeFinset :=
    fun _ h => mem_edgeFinset.mpr (edgeSet_mono hc (mem_edgeFinset.mp h))
  have hl : 1/4 ≤ share (1/2) j := by rw [halves]; norm_num
  have hl' : share (1/2) j ≤ 3/4 := by rw [halves]; norm_num
  refine ⟨h.directed.sub he,hq,?_,?_,small_step h.small hz j,?_⟩
  · rw [hh]
    exact ha.allowed
  · intro i
    rw [hh]
    exact out_step hd hj hl hl' (Nat.cast_nonneg _) (h.orient i) (ha.outward i)
  · intro i
    have hu' := obstacles_lift (o := o) (H := H) he i X Y
    have hf := (lift_projection o (all_kernel (hc.trans hs))).obstacles hr Y i
    have hstep : blockedBound (2*η) p (l+1) = blockedBound (2*η) p l + 16/log p ^ 2 := by
      rw [blockedBound,blockedBound,toll_step,add_assoc]
    rw [hstep]
    refine inherit_fraction hd.log hl hb hu (low_space hp hd hk (h.low hp hd hk he' i)).1
      (h.neighbors i) (free_step hz j k i) ?_
    refine le_trans (Nat.cast_le.mpr ((card_le_card hu').trans (card_union_le _ _))) ?_
    rw [Nat.cast_add]
    exact add_le_add (ha.blocked i) (by exact_mod_cast hf.trans (ht _))


end LinearArboricity.Payment.Prime.Marked
