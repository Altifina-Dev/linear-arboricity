import LinearArboricity.InitialDegree
import LinearArboricity.InitialBlocked

/-! The first packet has no stubs. All its positions come from the
kernel of the sparse remainder. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Signs

universe u v
variable {V : Type u} {C : Type v} [Fintype V] [Fintype C]
    {G H : SimpleGraph V} {k d : ℕ} {x y : V} {c : C} {cat : V → V → C}

variable {U : Finset V} {E : Finset (Sym2 V)} {o : V → V → Bool}

open Scale Potential

variable {B N : SimpleGraph V} {A : Finset (Finset V)} {X : Finset V} {q K : ℕ}
    {a : V → V → ℕ} {r : V → ℕ} {W : SimpleGraph V}

noncomputable def initialPacket (H : SimpleGraph V) (U : Finset V)
    (b : Full (endsOf W) q → Bool) : Packet V (Copy U) :=
  ⟨kernelSet H U,initialGraph H U b,original,fun i => (initialGraph H U b).degree i⟩

variable {b : Full (endsOf W) q → Bool} {m : ℝ}

omit [Fintype C] in
theorem initial_space (hg : G.IsRegularOfDegree d) (hi : Cover.Initial G A d B N X)
    (hh : H ≤ W) (hb : Oriented (endsOf W) q (kind W (classify H U cat)) b)
    (hr : Ranks G H d a) (hk : Kernel H univ U r (d / L2 d))
    (p : Pool.Large d) (hd : Transfer.Large K d) :
    Space G H d a (kernelSet H U) (initialGraph H U b) original X
      (fun i => (initialGraph H U b).degree i) := by
  have ht := initial_bounds hh hb hg hr.sub hk
  have hl (i) := (initial_lower p (ht i).1).1
  have he : Projection H (kernelSet H U) (initialGraph H U b) original :=
    lift_projection _ (Subset.refl _)
  refine ⟨he,hl,fun _ => le_rfl,fun i => Nat.cast_le.mpr (ht i).2,
    he.few hr.sub hi hg hd hl,?_⟩
  intro x i
  apply le_trans _ (initial_out p (ht i).1)
  letI : DecidableEq (Sym2 V) := rankDec
  exact (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (hr.size (x,original i))

omit [Fintype C] in
theorem initial_active (hg : G.IsRegularOfDegree d) (hi : Cover.Initial G A d B N X)
    (hh : H ≤ G \ (B ⊔ N))
    {b : Full (endsOf (G \ (B ⊔ N))) q → Bool}
    (hb : Oriented (endsOf (G \ (B ⊔ N))) q (kind _ (classify H U cat)) b)
    (hr : Ranks G H d a) (hk : Kernel H univ U r (d / L2 d))
    (p : Pool.Large d) (hd : Transfer.Large K d) (he : d = 2*q+1)
    (hstart : Start H d) (hm : 0 < m) (hm' : m ≤ L2 d ^ 2) :
    Active G H N d a X (girth d) 0 m q (initialPacket H U b) := by
  refine ⟨initial_space hg hi hh hb hr hk p hd,
    Allowed.first hstart p.regular.dpos hm hm' (initial_size p he),?_⟩
  intro e he hn
  obtain ⟨x,y,rfl⟩ : ∃ x y, e = s(x,y) := Sym2.inductionOn e fun x y => ⟨x,y,rfl⟩
  exact (hh (mem_kernelSet.mp he).1).2 (Or.inr hn)

end LinearArboricity.Splitting
