import LinearArboricity.SplitGroup

/-! Simultaneous solution of the fractional problem for one whole level
of groups, with a single enlargement of the receiver. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential Transfer Protect

universe u

variable {V C I : Type u} [Fintype V] [Fintype C] [Fintype I] {G : SimpleGraph V}
    {α σ b : ℝ} {τ : Bool → ℝ} {D K s g : ℕ} {P : Finset (Sym2 V)}
    {H M G₀ : SimpleGraph V} {X : Finset V} {J : Type*} [Fintype J] {μ : J → V → ℝ}
    {w : J → ℝ} {Z : Type*} [Fintype Z]

variable {q : Z → Group V C I} {z : Z → Sym2 V → Bool}

def Solution (G : SimpleGraph V) (D s g : ℕ) (α b : ℝ) (τ : Bool → ℝ)
    (q : Group V C I) (z : Sym2 V → Bool) (B : Finset ↥P) : Prop :=
  ∃ (u : Sym2 V → Bool) (f : C → ℝ),
    Second G q.E (B.image Subtype.val) s g (log D) b τ z u ∧
    Ordinary D q.n (assigned q.S z) (assigned q.T z) (assigned q.R z) α u ∧
    Correct (after (selected q.F q.A z) (label q.F q.A P) B) q.n (flex q.n q.S z)
      (fun y => hits (assigned q.S z y) u true) α f

theorem level (d : Transfer.Large K D) (hw : LargeWalk D)
    (lo : 1/4 ≤ α) (hi : α ≤ 3/4)
    (r : Transfer.Receiver G₀ H M X) (hd : ∀ i, G₀.degree i ≤ D)
    (a : ∀ i, Ready G G₀ M X D s g α b σ τ (q i))
    (unique : ∀ i j e, e ∈ (q i).E → e ∈ (q j).E → i = j)
    (hm : Measures μ w K D) :
    ∃ (z : Z → Sym2 V → Bool) (B : Finset ↥(candidates q z X)),
      Transfer.Receiver G₀ (enlarge H M B) (remain M B) (X ∪ Transfer.blocked M B) ∧
      Disjoint X (Transfer.blocked M B) ∧
      (∀ j, ∑ v ∈ Transfer.blocked M B, μ j v ≤ 2 / log D ^ 3 * w j) ∧
      (∀ e ∈ B, ∀ e' ∈ B, e' ∈ near G₀ (candidates q z X) e → e' = e) ∧
      ∀ i, Ordinary D (q i).n (q i).S (q i).T (q i).R (chance D) (z i) ∧
        Solution G D s g α b τ (q i) (z i) B := by
  obtain ⟨z,hz'⟩ := Classical.axiomOfChoice
    (fun i => (a i).parent.select (a i).copies.data d)
  have hz (i) := (hz' i).1
  have ho (i) := (hz' i).2
  let P := candidates q z X
  have hp := Ready.prepare a d hw ho
  have hv (i) : Tests P (trial (q i) (z i) D P) D :=
    Before.valid (hp i) d
  have he : Eligible G₀ M P D := candidates_move r hd (fun i => (a i).outside)
  have ht := Tests.join hv (fun i j _ _ e h₁ h₂ =>
    unique i j e.val (label_support (a i).link h₁) (label_support (a j).link h₂))
  obtain ⟨_,B,_,hb,hr,hx,ht',_⟩ := exists_transfer d r he ht hm
  refine ⟨z,B,hr,hx,ht',hb.separate,fun i => ⟨ho i,?_⟩⟩
  have loss' := transferred d (hp i) B (fun v => hb.lower ⟨i,v⟩)
  exact (a i).parent.complete (a i).copies.data d lo hi (hz i) (ho i) (hp i) B loss'

end LinearArboricity.Splitting
