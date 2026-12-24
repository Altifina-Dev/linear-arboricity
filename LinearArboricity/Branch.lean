import LinearArboricity.TransferBounds
import LinearArboricity.BranchErrors

/-! The numerical induction for the initial chain of coarse splits.
The current kernel edges are a subset of the original kernel and
all other edge categories may be specified anew in each split. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Potential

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

structure Branch (G H N : SimpleGraph V) (U X : Finset V) (d k l : ℕ) (m : ℝ)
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
    blockBound d l * kernelDegree U o H E i

theorem Branch.active (h : Branch G H N U X d k l m a o T E)
    (hp : Pool.Large d) (hd : Transfer.Large K d)
    (hw : LargeWalk d) (hj : (l : ℝ) ≤ 10*log d)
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
    exact mul_le_mul_of_nonneg_right (block_small hd (log_huge hw) hj) (Nat.cast_nonneg _)
  · intro x i
    exact (h.orient _).trans (out_space hp hd hj hk (h.degree i))

theorem costs_bounds (hs : Stage.Split (Stage.minimum d) k u) (j : Bool) :
    1/4 ≤ share ((u : ℝ)/k) j ∧ share ((u : ℝ)/k) j ≤ 3/4 := by
  obtain ⟨_,hl,hu,_⟩ := cost_share hs
  refine ⟨share_min hl hu j,?_⟩
  cases j
  · change 1 - (u : ℝ)/k ≤ 3/4
    linarith
  · exact hu

omit [Fintype C] [Fintype J] in
theorem Branch.step (h : Branch G H N U X d k l m a o T E)
    (r : Ranks G H d a) (hp : Pool.Large d) (hd : Transfer.Large K d)
    (hw : LargeWalk d) (hj : (l : ℝ) ≤ 10*log d) (hk : L2 d ^ 2 / 2 ≤ k)
    (hn : N ≤ G) (hs : Stage.Split (Stage.minimum d) k u)
    (div : Division G H L N X U T E o a d k u l m c μ w P B Z) (j : Bool) :
    Branch G H (remain N B) U (X ∪ Transfer.blocked N B) d (costs k u j) (l+1)
      m a o (Z j) (Z j ∩ E) := by
  obtain ⟨hl,hu⟩ := costs_bounds hs j
  have he := (cost_share hs).2.2.2 j
  have ha := div.counts j
  have hb := div.bounds j
  have hh := div.kernel_step h.kernel (h.directed.sub h.set) j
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
    have hstep : blockBound d (l+1) = blockBound d l + 16/log d ^ 2 := by
      rw [blockBound,blockBound,toll_step,add_assoc]
    have he' : blockBound d l ≤ 1 := (block_small hd (log_huge hw) hj).trans (by norm_num)
    have ht : 0 ≤ blockBound d l := by
      have := hd.pos
      unfold blockBound toll
      positivity
    rw [hstep]
    exact inherit_fraction hd.log hl ht he' (low_space hp hd hk (h.degree i)).1
      (h.neighbors i) (by linarith only [(abs_le.mp (hh i)).1])
      (div.obstacle_step h.kernel r.sub hn j i)

end LinearArboricity.Splitting

/-! Initializing the coarse induction with the stronger bounds
needed to continue splitting. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Potential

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

theorem start_out (hp : Pool.Large d) (he : d = 2*k+1) :
    Body.cutoff d ≤ outBound d 0 k := by
  have hh := initial_size hp he
  have hl := hp.regular.pos
  have h : Body.cutoff d ≤ 8*k / L2 d ^ 10 := by
    have hu := (div_le_iff₀ hl).mp hh
    unfold Body.cutoff
    field_simp
    linarith only [hu,hp.regular.dpos]
  rw [outBound,toll,Nat.cast_zero,zero_mul,add_zero,one_mul]
  have hw := zero_lt_one.trans hp.sizes.log_degree
  exact h.trans (le_add_of_nonneg_right (by positivity))

theorem start_block (hd : Transfer.Large K d) {x : ℝ} (hx : log d^1100 ≤ x) :
    2*log d^8 ≤ blockBound d 0*x := by
  have hl := hd.log
  have hh := hd.pos
  rw [blockBound,toll,Nat.cast_zero,zero_mul,add_zero,one_div,inv_mul_eq_div,
    le_div_iff₀ hh]
  apply le_trans _ hx
  rw [mul_assoc,← pow_succ]
  apply le_trans (mul_le_mul_of_nonneg_right (by linarith only [hl] : 2 ≤ log d)
    (pow_nonneg hh.le _))
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by linarith only [hl]) (by decide)

theorem first_branch {A : Finset (Finset V)} (hg : G.IsRegularOfDegree d)
    (hi : Cover.Initial G A d L N X) (hh : H ≤ G \ (L ⊔ N))
    (h : Opening G L N H X U k d a r)
    (hd : Transfer.Large K d) (hp : Pool.Large d) (he : d = 2*k+1)
    (hm : 0 < m) (hm' : m ≤ L2 d ^ 2) :
    ∃ o, Branch G H N U X d k 0 m a o (edgeList (G \ (L ⊔ N))) (kernelSet H U) := by
  obtain ⟨b,hb,hb'⟩ := h.choices (fun _ _ => (ULift.up () : ULift.{u} Unit))
  have ho := directed_edges _ b
  have hq := initial_quota hb
  have ha := hb' m hm hm'
  have hl := initial_bounds hh hb hg h.ranks.sub h.order
  have ht : kernelSet H U ⊆ edgeList (G \ (L ⊔ N)) := by
    intro e he
    exact mem_list.mpr (edgeSet_mono hh (mem_edgeFinset.mp (mem_filter.mp he).1))
  refine ⟨_,ht,Subset.refl _,ho,hq,ha.outside,ha.allowed,?_,?_,?_⟩
  · intro i
    have hu := (initial_lower hp (hl i).1).2
    have hkd : (k : ℝ) ≤ d := by exact_mod_cast (show k ≤ d by omega)
    have hw := (div_le_div_of_nonneg_right hkd hp.regular.pos.le).trans hu
    change (k : ℝ)/(4*L2 d) - 8 ≤ ((initialGraph H U b).degree i : ℝ)
    rw [show (k : ℝ)/(4*L2 d) = k/L2 d/4 by ring]
    linarith only [hw]
  · intro j
    letI : DecidableEq (Sym2 V) := rankDec
    exact (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans
      ((h.ranks.size j).trans (start_out hp he))
  · intro i
    apply le_trans _ (start_block hd (ha.room.large i))
    have ht' := ha.room.projection.obstacles h.ranks.sub X i
    exact (Nat.cast_le.mpr ht').trans (initial_obstacles hi hg hd _)

end LinearArboricity.Splitting
