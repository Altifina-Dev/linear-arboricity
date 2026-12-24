import LinearArboricity.CoarseSplit
import LinearArboricity.PacketOpening

/-! The first integral split of the prepared regular graph, including
the transfer to the receiver and the error estimates for both groups. -/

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
    {r : V → ℕ} {u : ℕ}

noncomputable def costs (k u : ℕ) (j : Bool) := if j then u else k-u

theorem cost_share (hs : Stage.Split (Stage.minimum d) k u) :
    0 < k ∧ 1/4 ≤ (u : ℝ)/k ∧ (u : ℝ)/k ≤ 3/4 ∧
    ∀ j, (costs k u j : ℝ) = share ((u : ℝ)/k) j * k := by
  have hh := hs.power.pos
  have hu := hs.upper
  have hk : 0 < k := by omega
  have hk' : (0 : ℝ) < k := by positivity
  have hl : (k : ℝ) < 4 * u := by exact_mod_cast hs.lower
  have hu' : 2 * (u : ℝ) ≤ k := by exact_mod_cast hu
  refine ⟨hk,(le_div_iff₀ hk').mpr (by linarith),
    (div_le_iff₀ hk').mpr (by linarith),?_⟩
  intro j
  cases j
  · change ((k-u : ℕ) : ℝ) = (1 - (u : ℝ)/k) * k
    rw [Nat.cast_sub (by omega),sub_mul,one_mul,div_mul_cancel₀ _ hk'.ne']
  · exact (div_mul_cancel₀ _ hk'.ne').symm

structure Division (G H L N : SimpleGraph V) (X U : Finset V) (T E : Finset (Sym2 V))
    (o : V → V → Bool) (a : V → V → ℕ) (d k u l : ℕ) (m : ℝ)
    (c : V → V → C) (μ : J → V → ℝ) (w : J → ℝ) (P : Finset (Sym2 V))
    (B : Finset ↥P) (Y : Bool → Finset (Sym2 V)) : Prop where
  eligible : Eligible G N P d
  kernel : P ⊆ E
  receiver : Transfer.Receiver G (enlarge L N B) (remain N B) (X ∪ Transfer.blocked N B)
  fresh : Disjoint X (Transfer.blocked N B)
  measure : ∀ j, ∑ v ∈ Transfer.blocked N B, μ j v ≤ 2 / Real.log d ^ 3 * w j
  separated : ∀ e ∈ B, ∀ e' ∈ B, e' ∈ near G P e → e' = e
  divide : Balance.Divide (T \ B.image Subtype.val) Y
  counts : ∀ j, Allocated T E (B.image Subtype.val) o c ((u : ℝ)/k) (Y j) j (costs k u j)
  bounds : ∀ j, Preserved G H d a E (lifted U o H E) original X (kernelDegree U o H E)
    (girth d) l m k ((u : ℝ)/k) (Y j ∩ E) j

theorem divide (r : Ranks G H d a)
    (hd : Transfer.Large K d) (hw : LargeWalk d) (hp : Pool.Large d)
    (hm : 0 < m) (hs : Stage.Split (Stage.minimum d) k u)
    (hr : Transfer.Receiver G L N X)
    (h : Active G H N d a X (girth d) l m k (coarsePacket U o H E))
    (hμ : Measures μ w K d) (ho : DirectedSet T o) (hq : Quota T o k) (ht : E ⊆ T)
    (he : E ⊆ kernelSet H U) (c : V → V → C) :
    ∃ P B Y, Division G H L N X U T E o a d k u l m c μ w P B Y := by
  obtain ⟨hk,hl,hu,hc⟩ := cost_share hs
  obtain ⟨P,B,Y,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ :=
    split_coarse r hd hw hp le_rfl hm hk hl hu hr h hμ ho hq ht he c hc
  exact ⟨P,B,Y,h₁,h₂,h₃,h₄,h₅,h₆,h₇,fun j => (h₈ j).1,fun j => (h₈ j).2⟩

noncomputable def edgeList (W : SimpleGraph V) := W.edgeFinset

theorem mem_list {W : SimpleGraph V} : e ∈ edgeList W ↔ e ∈ W.edgeSet := mem_edgeFinset

theorem first_split (h : Opening G L N H X U k d a r)
    (hh : H ≤ G \ (L ⊔ N))
    (hd : Transfer.Large K d) (hw : LargeWalk d) (hp : Pool.Large d)
    (hm : 0 < m) (hm' : m ≤ L2 d ^ 2)
    (hs : Stage.Split (Stage.minimum d) k u)
    (hμ : Measures μ w K d) (c : V → V → C) :
    ∃ o P B Y, DirectedSet (edgeList (G \ (L ⊔ N))) o ∧
      Quota (edgeList (G \ (L ⊔ N))) o k ∧
      Active G H N d a X (girth d) 0 m k (coarsePacket U o H (kernelSet H U)) ∧
      Division G H L N X U (edgeList (G \ (L ⊔ N))) (kernelSet H U)
        o a d k u 0 m c μ w P B Y := by
  obtain ⟨b,hb,hb'⟩ := h.choices (fun _ _ => (ULift.up () : ULift.{u} Unit))
  have ho := directed_edges _ b
  have hq := initial_quota hb
  have he : kernelSet H U ⊆ edgeList (G \ (L ⊔ N)) := by
    intro e he
    exact mem_list.mpr (edgeSet_mono hh (mem_edgeFinset.mp (mem_filter.mp he).1))
  have hA := hb' m hm hm'
  obtain ⟨P,B,Y,h'⟩ := divide h.ranks hd hw hp hm hs h.receiver hA hμ ho hq he
    (Subset.refl _) c
  exact ⟨_,P,B,Y,ho,hq,hA,h'⟩

end LinearArboricity.Splitting
