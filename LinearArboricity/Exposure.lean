import LinearArboricity.Custody

/-! The receiver, the costs of transfers and the conservation of real edges. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Splitting Transfer Balance

universe u

variable {V I : Type u} [Fintype V] [Fintype I] {G L N L₀ N₀ A : SimpleGraph V}
    {d r : ℕ} {P : Finset (Sym2 V)} {B : Finset ↥P}
    {T : I → Finset (Sym2 V)} {Y : I × Bool → Finset (Sym2 V)}
    {W : Type*} {μ : W → V → ℝ} {ν : W → ℝ} {X X₀ : Finset V}

structure Exposure (G L₀ N₀ A : SimpleGraph V) (X₀ : Finset V)
    (μ : W → V → ℝ) (ν : W → ℝ) (d r : ℕ)
    (L N : SimpleGraph V) (X : Finset V) (T : I → Finset (Sym2 V)) : Prop where
  receiver : Transfer.Receiver G L N X
  extends_receiver : L₀ ⊔ N₀ ≤ L ⊔ N
  grows : X₀ ⊆ X
  cost : ∀ a, ∑ v ∈ X \ X₀, μ a v ≤ r * (2 / log d ^ 3) * ν a
  account : ∀ e : Sym2 V, tick (e ∈ (L₀ ⊔ N₀).edgeSet) + tick (e ∈ A.edgeSet) =
    tick (e ∈ (L ⊔ N).edgeSet) + ledger T e
  free : ∀ i, ∀ e ∈ T i, e ∉ (L ⊔ N).edgeSet
  unique : Exclusive T

omit [Fintype V] [Fintype I] in
theorem exclusive_child {M : Finset (Sym2 V)}
    (h : Exclusive T) (hs : ∀ i, Divide (T i \ M) (fun b => Y (i,b))) :
    Exclusive Y := by
  rintro ⟨i,a⟩ ⟨j,b⟩ e he hf
  have hh := (hs i e a).mp he
  have h' := (hs j e b).mp hf
  have h0 := h i j e (mem_sdiff.mp hh.1).1 (mem_sdiff.mp h'.1).1
  subst j
  have hh' : b ≠ (!a) := fun h => hh.2 (h ▸ hf)
  cases b <;> cases a <;> first | rfl | exact (hh' rfl).elim

theorem Exposure.advance (p : Exposure G L₀ N₀ A X₀ μ ν d r L N X T)
    (h : Eligible G N P d) (hp : ∀ e ∈ P, ∃ i, e ∈ T i)
    (hr : Transfer.Receiver G (enlarge L N B) (remain N B) (X ∪ Transfer.blocked N B))
    (hx : Disjoint X (Transfer.blocked N B))
    (hc : ∀ a, ∑ v ∈ Transfer.blocked N B, μ a v ≤ 2/log d ^ 3 * ν a)
    (hs : ∀ i, Divide (T i \ B.image Subtype.val) (fun b => Y (i,b))) :
    Exposure G L₀ N₀ A X₀ μ ν d (r+1) (enlarge L N B) (remain N B)
      (X ∪ Transfer.blocked N B) Y := by
  refine ⟨hr,p.extends_receiver.trans ?_,p.grows.trans subset_union_left,?_,
    fun e => (p.account e).trans (balance h hp p.unique p.free hs e),?_,
    exclusive_child p.unique hs⟩
  · intro x y he
    exact (added h L B s(x,y)).mpr (Or.inl he)
  · intro a
    have he : (X ∪ Transfer.blocked N B) \ X₀ = (X \ X₀) ∪ Transfer.blocked N B := by
      ext v
      have hh : v ∈ X₀ → v ∉ Transfer.blocked N B := fun hv => disjoint_left.mp hx (p.grows hv)
      simp only [mem_sdiff,mem_union]
      tauto
    rw [he,sum_union (Disjoint.mono_left sdiff_subset hx)]
    exact (add_le_add (p.cost a) (hc a)).trans_eq (by rw [Nat.cast_succ]; ring)
  · rintro ⟨i,b⟩ e he
    obtain ⟨ht,hm⟩ := mem_sdiff.mp ((hs i e b).mp he).1
    rw [added h]
    exact not_or.mpr ⟨p.free i e ht,hm⟩

theorem Exposure.static (p : Exposure G L₀ N₀ A X₀ μ ν d r L N X T)
    (hs : ∀ i, Divide (T i) (fun b => Y (i,b))) :
    Exposure G L₀ N₀ A X₀ μ ν d r L N X Y := by
  have hd : ∀ i, Divide (T i \ ∅) (fun b => Y (i,b)) := by simpa using hs
  refine ⟨p.receiver,p.extends_receiver,p.grows,p.cost,?_,?_,exclusive_child p.unique hd⟩
  · intro e
    rw [ledger_branch hd,if_neg (notMem_empty e)]
    exact p.account e
  · rintro ⟨i,b⟩ e he
    exact p.free _ e ((hs i e b).mp he).1

end LinearArboricity.Channel
