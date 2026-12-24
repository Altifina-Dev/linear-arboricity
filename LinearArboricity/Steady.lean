import LinearArboricity.Branch
import LinearArboricity.ChannelTransfer

/-! The kernel estimates of a group during a stage. The initial
proportion of blocked neighbors may now be larger than at the
start of the coarse splits. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel
open Potential Splitting

universe u v
variable {V : Type u} [Fintype V] {C : Type v} [Fintype C]
    {G H : SimpleGraph V} {U X : Finset V} {o : V → V → Bool}
    {T E Y M : Finset (Sym2 V)} {c : V → V → C} {e : Sym2 V}
    {i j : Bool} {x y : V} {k d K : ℕ}

variable {b : Sym2 V → Bool} {α : ℝ} {f : Sym2 V → ℝ} {p : C}

variable {P : Finset (Sym2 V)} {B : Finset ↥P} {a : V → V → ℕ}
    {m : ℝ} {g l : ℕ} {cost : Bool → ℕ}

open Transfer Protect Signs Scale

variable {L N : SimpleGraph V} {J : Type*} [Fintype J] {μ : J → V → ℝ} {w : J → ℝ}
    {r : V → ℕ} {u : ℕ} {Z : Bool → Finset (Sym2 V)}

open Real

variable {δ : ℝ}

structure Steady (G H N : SimpleGraph V) (U X : Finset V) (d k l : ℕ) (m δ : ℝ)
    (a : V → V → ℕ) (o : V → V → Bool) (T E : Finset (Sym2 V)) : Prop where
  set : E ⊆ T
  kernel : E ⊆ kernelSet H U
  directed : DirectedSet T o
  quota : Quota T o k
  outside : ∀ e ∈ E, e ∉ N.edgeSet
  allowed : Allowed H E d (girth d) l m k
  degree : ∀ i, (k : ℝ)/(4*L2 d) - 8 ≤ kernelDegree U o H E i
  orient : ∀ p, ((rows G H d a E p).card : ℝ) ≤ outBound d l k
  neighbors : ∀ i, ((obstructed (lifted U o H E) original X i).card : ℝ) ≤
    (δ + Splitting.toll d l) * kernelDegree U o H E i

theorem Steady.active (h : Steady G H N U X d k l m δ a o T E)
    (hp : Pool.Large d) (hd : Transfer.Large K d)
    (hb : δ + Splitting.toll d l ≤ 1/64) (hj : (l : ℝ) ≤ 10*log d)
    (hk : L2 d ^ 2 / 2 ≤ k) (hu : k ≤ d) :
    Active G H N d a X (girth d) l m k (coarsePacket U o H E) := by
  refine ⟨?_,h.allowed,h.outside⟩
  change Space G H d a E (lifted U o H E) original X (kernelDegree U o H E)
  refine ⟨lift_projection o h.kernel,fun i => (low_space hp hd hk (h.degree i)).1,
    fun _ => le_rfl,?_,?_,?_⟩
  · intro i
    rw [← kernel_card h.kernel (h.directed.sub h.set)]
    exact Nat.cast_le.mpr ((card_le_card (occupied_sub h.set)).trans
      ((h.quota.size _ _).trans hu))
  · intro i
    apply (h.neighbors i).trans
    rw [div_eq_mul_one_div,mul_comm (kernelDegree U o H E i)]
    exact mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)
  · intro x i
    exact (h.orient _).trans (out_space hp hd hj hk (h.degree i))

omit [Fintype C] in
theorem Steady.child (h : Steady G H N U X d (2*k) l m δ a o T E)
    (r : Ranks G H d a) (hp : Pool.Large d) (hd : Transfer.Large K d)
    (hj : (l : ℝ) ≤ 10*log d) (hk : L2 d ^ 2 / 2 ≤ ((2*k:ℕ) : ℝ))
    (hδ : 0 ≤ δ) (hd' : δ + Splitting.toll d l ≤ 1) (hn : N ≤ G)
    (hel : Eligible G N P d) (hz : Round G N P (fun _ : Empty => fun _ => 0) ∅ d B)
    (ha : Allocated T E (B.image Subtype.val) o c (1/2) Y j k)
    (hb : Preserved G H d a E (lifted U o H E) original X (kernelDegree U o H E)
      (girth d) l m ((2*k:ℕ):ℝ) (1/2) (Y ∩ E) j) :
    Steady G H (remain N B) U (X ∪ Transfer.blocked N B) d k (l+1)
      m δ a o Y (Y ∩ E) := by
  have hl : 1/4 ≤ share (1/2) j := by cases j <;> norm_num [share,Sampling.coin]
  have hu : share (1/2) j ≤ 3/4 := by cases j <;> norm_num [share,Sampling.coin]
  have he : (k : ℝ) = share (1/2) j * ((2*k:ℕ):ℝ) := by
    cases j <;> norm_num [share,Sampling.coin] <;> ring
  have hh := kernel_step hz h.kernel (h.directed.sub h.set) ha
  refine ⟨inter_subset_left,inter_subset_right.trans h.kernel,
    h.directed.sub (ha.subset.trans sdiff_subset),ha.space,?_,?_,?_,?_,?_⟩
  · intro e he hm
    exact h.outside _ (mem_inter.mp he).2
      (edgeSet_mono (Cycles.keep_le N (· ∉ Transfer.blocked N B)) hm)
  · rw [he]
    exact hb.allowed
  · intro i
    rw [he,mul_div_assoc]
    exact inherit_low hl hu (h.degree i)
      (by linarith only [(abs_le.mp (hh i)).1])
  · intro p
    rw [he]
    exact out_step hd hj hl hu (Nat.cast_nonneg _) (h.orient p) (hb.outward p)
  · intro i
    have ht : 0 ≤ δ + Splitting.toll d l := by
      unfold Splitting.toll
      positivity
    rw [toll_step,← add_assoc]
    exact inherit_fraction hd.log hl ht hd' (low_space hp hd hk (h.degree i)).1
      (h.neighbors i) (by linarith only [(abs_le.mp (hh i)).1])
      (obstacle_step hz h.kernel r.sub hn j i hel hb)

end LinearArboricity.Channel
