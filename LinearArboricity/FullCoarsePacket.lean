import LinearArboricity.Branch

/-! Initial packet in a subgraph of a regular graph. Bounds on
blocked vertices apply before the deletions and hence afterwards. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Sockets
open Splitting
open Signs

universe u v
variable {V : Type u} {C : Type v} [Fintype V] [Fintype C]
    {G H : SimpleGraph V} {k d : ℕ} {x y : V} {c : C} {cat : V → V → C}

variable {U : Finset V} {E : Finset (Sym2 V)} {o : V → V → Bool}

open Scale Potential

variable {B N : SimpleGraph V} {A : Finset (Finset V)} {X : Finset V} {q K : ℕ}
    {a : V → V → ℕ} {r : V → ℕ} {W : SimpleGraph V}

variable {L N₀ G₀ : SimpleGraph V}

variable {b : Full (endsOf W) q → Bool} {m : ℝ}

omit [Fintype C] in
theorem initial_space (sub : G ≤ G₀) (hg : G₀.IsRegularOfDegree d) (hi : Cover.Initial G₀ A d B N X)
    (hh : H ≤ W) (hb : Oriented (endsOf W) q (kind W (classify H U cat)) b)
    (hr : Ranks G H d a) (hk : Kernel H univ U r (d / L2 d))
    (p : Pool.Large d) (hd : Transfer.Large K d) :
    Space G H d a (kernelSet H U) (initialGraph H U b) original X
      (fun i => (initialGraph H U b).degree i) := by
  have ht := initial_bounds hh hb hg (hr.sub.trans sub) hk
  have hl (i) := (initial_lower p (ht i).1).1
  have he : Projection H (kernelSet H U) (initialGraph H U b) original :=
    lift_projection _ (Subset.refl _)
  refine ⟨he,hl,fun _ => le_rfl,fun i => Nat.cast_le.mpr (ht i).2,
    he.few (hr.sub.trans sub) hi hg hd hl,?_⟩
  intro x i
  apply le_trans _ (initial_out p (ht i).1)
  letI : DecidableEq (Sym2 V) := rankDec
  exact (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (hr.size (x,original i))

omit [Fintype C] in
theorem initial_active (sub : G ≤ G₀) (hg : G₀.IsRegularOfDegree d) (hi : Cover.Initial G₀ A d B N X)
    (hh : H ≤ G \ (B ⊔ N))
    {b : Full (endsOf (G \ (B ⊔ N))) q → Bool}
    (hb : Oriented (endsOf (G \ (B ⊔ N))) q (kind _ (classify H U cat)) b)
    (hr : Ranks G H d a) (hk : Kernel H univ U r (d / L2 d))
    (p : Pool.Large d) (hd : Transfer.Large K d) (he : d = 2*q+1)
    (hstart : Start H d) (hm : 0 < m) (hm' : m ≤ L2 d ^ 2) :
    Active G H N d a X (girth d) 0 m q (initialPacket H U b) := by
  refine ⟨Sockets.initial_space sub hg hi hh hb hr hk p hd,
    Allowed.first hstart p.regular.dpos hm hm' (initial_size p he),?_⟩
  intro e he hn
  obtain ⟨x,y,rfl⟩ : ∃ x y, e = s(x,y) := Sym2.inductionOn e fun x y => ⟨x,y,rfl⟩
  exact (hh (mem_kernelSet.mp he).1).2 (Or.inr hn)

theorem first_branch {A : Finset (Finset V)} (sub : G ≤ G₀) (hg : G₀.IsRegularOfDegree d)
    (hi : Cover.Initial G₀ A d L N X) (hh : H ≤ G \ (L ⊔ N))
    (h : Opening G L N H X U k d a r)
    (hd : Transfer.Large K d) (hp : Pool.Large d) (he : d = 2*k+1)
    (hm : 0 < m) (hm' : m ≤ L2 d ^ 2) :
    ∃ o, Branch G H N U X d k 0 m a o (edgeList (G \ (L ⊔ N))) (kernelSet H U) := by
  obtain ⟨b,hb,hb'⟩ := h.choices (fun _ _ => (ULift.up () : ULift.{u} Unit))
  have ho := directed_edges _ b
  have hq := initial_quota hb
  have ha := hb' m hm hm'
  have hl := initial_bounds hh hb hg (h.ranks.sub.trans sub) h.order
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
    have ht' := ha.room.projection.obstacles (h.ranks.sub.trans sub) X i
    exact (Nat.cast_le.mpr ht').trans (initial_obstacles hi hg hd _)

end LinearArboricity.Sockets
