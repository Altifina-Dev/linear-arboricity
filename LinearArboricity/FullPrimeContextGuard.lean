import LinearArboricity.FullPrimeContextStart
import LinearArboricity.FullPrimeLocal

/-! Control of the local outgoing edge rows, with slack for the
factor two loss in converting an orientation into an order. -/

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

open Transfer

variable {P : Finset (Sym2 V)} {B : Finset ↥P} {g : ℕ}

lemma local_divide (he : Eligible G M P p) (hs : F ≤ H) (ho : DirectedSet F.edgeFinset o)
    (hq : Seats σ S w F.edgeFinset o (2*k))
    (hc : LocalCertified H p a F.edgeFinset (lifted univ o H F.edgeFinset)
      original X (free σ S w (2*k)) g l m (2*k : ℕ) (1/2) B) :
    ∃ (C : Bool → SimpleGraph V) (z : Dir V), Evenly σ S w (1/2) z ∧
      (∀ e, count (F \ moved B) e = count (C false) e + count (C true) e) ∧
      ∀ j, C j ≤ F ∧ Seats σ (Balance.piece S z j) w (C j).edgeFinset o k ∧
        LocalPreserved H p a F.edgeFinset (lifted univ o H F.edgeFinset)
          original X (free σ S w (2*k)) g l m (2*k : ℕ) (1/2) (C j).edgeFinset j := by
  obtain ⟨f,t,hf,hc⟩ := hc
  obtain ⟨b,z,hz,hb,hq'⟩ := allocate hs ho hq hf
  refine ⟨piece (F \ moved B) b,z,hz,piece_count _ _,?_⟩
  intro j
  have hs' : Balance.piece (F.edgeFinset \ B.image Subtype.val) b j ⊆ F.edgeFinset :=
    (filter_subset _ _).trans sdiff_subset
  have ht : Takes F.edgeFinset (Balance.piece (F.edgeFinset \ B.image Subtype.val) b j)
      B f j := by
    refine ⟨hs',fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).2,?_⟩
    intro e hh
    obtain ⟨hm,hz⟩ := mem_filter.mp hh
    cases j
    · exact fun h => by have := (hb _ hm).2 h; simp [this] at hz
    · exact fun h => by have := (hb _ hm).1 h; simp [this] at hz
  have hw := after_transfer he F B
  unfold edgeList at hw
  rw [piece_set,hw]
  refine ⟨?_,hq' j,hc _ j ht⟩
  intro x y he'
  apply (mem_edgeFinset (G := F) (e := s(x,y))).mp
  apply hs'
  rw [← hw,← piece_set]
  exact mem_edgeFinset.mpr he'


structure LocalGuard (σ : Spec V) (S : Bag V) (w : Dir V) (H F : SimpleGraph V) (Y : Finset V) (a : V → V → ℕ)
    (o : V → V → Bool) (η : ℝ) (p k m l : ℕ) : Prop where
  directed : DirectedSet F.edgeFinset o
  quota : Seats σ S w F.edgeFinset o k
  allowed : Allowed H F.edgeFinset p (Free.girth p) l m k
  orient : ∀ i, ((rows H H (p-2) a F.edgeFinset i).card:ℝ) ≤ outBound p l (16*k)
  small : Small σ S (8*η*k+100)
  neighbors : ∀ i, ((obstructed (lifted univ o H F.edgeFinset) original Y i).card:ℝ) ≤
    blockedBound (2*η) p l * free σ S w k i


lemma LocalGuard.plain (h : LocalGuard σ S w H F Y a o η p k m l)
    (hb : 0 ≤ blockedBound (2*η) p l) :
    Prime.Guard H H F Y (fun _ _ => 0) o (2*η) p k m l := by
  refine ⟨h.directed,h.quota.quota,h.allowed,?_,fun i => (h.neighbors i).trans ?_⟩
  · intro j
    have hu : outs H H p (fun _ _ => 0) j = ∅ := by
      ext e
      simp [mem_out]
    have hw : 0 ≤ log (p:ℝ) := by
      rcases Nat.eq_zero_or_pos p with he|he
      · simp [he]
      exact Real.log_nonneg (by exact_mod_cast he)
    letI : DecidableEq (Sym2 V) := rankDec
    rw [rows,hu,empty_inter,card_empty,Nat.cast_zero,outBound,toll,L2,Scale.E]
    positivity
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) hb

lemma LocalGuard.low (h : LocalGuard σ S w H F Y a o η p k m l)
    (hp : Pool.Large p) (hd : Transfer.Large r p) (hk : L2 p^2/2 ≤ k)
    (he : 8*η ≤ 1/4) (i : Copies V) :
    (k:ℝ)/(4*L2 p)-8 ≤ free σ S w k i := by
  refine le_trans ?_ (half hp hd hk h.small he w i)
  exact (sub_le_self _ (by norm_num)).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num)
      (by linarith only [hp.regular.one]))

lemma LocalGuard.active (h : LocalGuard σ S w H F Y a o η p k m l)
    (he' : 8*η ≤ 1/4) (hp : Pool.Large p) (hd : Transfer.Large r p)
    (hj : (l:ℝ) ≤ 10*log p) (hk : L2 p^2/2 ≤ k) (hu : k ≤ p)
    (hs : F ≤ H) (ho : ∀ e ∈ F.edgeSet, e ∉ M.edgeSet)
    (hb : blockedBound (2*η) p l ≤ 1/64) :
    LocalActive H M p a Y (Free.girth p) l m k (packet σ S w H F o k) := by
  refine ⟨?_,h.allowed,fun _ he => ho _ (mem_edgeFinset.mp he)⟩
  change LocalSpace H p a F.edgeFinset (lifted univ o H F.edgeFinset) original Y (free σ S w k)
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
    have hg : (k : ℝ) ≤ 16*k := by linarith only [Nat.cast_nonneg (α := ℝ) k]
    refine (h.orient _).trans (out_space hp hd hj (hk.trans hg) ?_)
    refine le_trans ?_ (half hp hd hk h.small he' w i)
    apply le_trans (sub_le_self _ (by norm_num : (0:ℝ) ≤ 8))
    rw [div_le_iff₀ (by have := hp.regular.pos; positivity)]
    linarith only [mul_le_mul_of_nonneg_left hp.regular.scale (Nat.cast_nonneg (α := ℝ) k),
      Nat.cast_nonneg (α := ℝ) k]

lemma LocalGuard.step {C : SimpleGraph V} {j : Bool}
    (h : LocalGuard σ S w H F X a o η p (2*k) m l)
    (he' : 8*η ≤ 1/4) (hp : Pool.Large p) (hd : Transfer.Large r p)
    (hj : (l:ℝ) ≤ 10*log p) (hk : L2 p^2/2 ≤ (2*k:ℕ))
    (hs : F ≤ H) (hr : H ≤ G) (ht : ∀ v, degIn G Y v ≤ 4)
    (hb : 0 ≤ blockedBound (2*η) p l) (hu : blockedBound (2*η) p l ≤ 1)
    (hc : C ≤ F) (hz : Evenly σ S w (1/2) z)
    (hq : Seats σ (Balance.piece S z j) w C.edgeFinset o k)
    (ha : LocalPreserved H p a F.edgeFinset (lifted univ o H F.edgeFinset)
      original X (free σ S w (2*k)) (Free.girth p) l m (2*k : ℕ) (1/2) C.edgeFinset j) :
    LocalGuard σ (Balance.piece S z j) w H C (X ∪ Y) a o η p k m (l+1) := by
  have hh : (k : ℝ) = share (1/2) j * ((2*k:ℕ):ℝ) := by rw [halves]; push_cast; ring
  have he : C.edgeFinset ⊆ F.edgeFinset :=
    fun _ h => mem_edgeFinset.mpr (edgeSet_mono hc (mem_edgeFinset.mp h))
  have hl : 1/4 ≤ share (1/2) j := by rw [halves]; norm_num
  have hl' : share (1/2) j ≤ 3/4 := by rw [halves]; norm_num
  refine ⟨h.directed.sub he,hq,?_,?_,small_step h.small hz j,?_⟩
  · rw [hh]
    exact ha.allowed
  · intro i
    rw [hh,mul_left_comm (16:ℝ)]
    exact out_step hd hj hl hl' (by positivity) (h.orient i) (ha.outward i)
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
