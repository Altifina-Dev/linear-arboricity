import LinearArboricity.PaymentBoardBranch

/-! Initial labels for the two opposite ends of every virtual
edge. Flipping the end preserves the hub and reverses the vote,
so the initial imbalance at each hub vanishes. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential Body

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

namespace First

abbrev UnitGroup := PUnit.{u+1}
abbrev Tag (b : Setup V) (i : b.Time) := Σ j : b.BodyID, RealEdge (virtual b i j) × Bool

noncomputable def labels (D : b.Tasks i) (o : V → V → Bool) :
    Labels (Tag b i) b.BodyID UnitGroup V where
  col := Sigma.fst
  grp := fun _ => PUnit.unit
  vtx := fun z => extremity o z.2.2 z.2.1.val
  dir := fun z => z.2.2
  side := fun j v => decide (v ∈ (D j).A)

def flip (z : Tag b i) : Tag b i := ⟨z.1,z.2.1,!z.2.2⟩

lemma twice (z : Tag b i) : flip (flip z) = z := by simp [flip]

lemma tagged_edge (z : Tag b i) : z.2.1.val ∈ b.E i ∧ z.2.1.val ∈ z.1.val.edgeSet := by
  have he := mem_edgeFinset.mp z.2.1.property
  generalize z.2.1.val = e at he ⊢
  induction e using Sym2.inductionOn with
  | _ u v => exact ⟨he.2,he.1⟩

variable (D) (o : V → V → Bool)

lemma tag_pair (z : Tag b i) :
    s((labels D o).vtx z,(labels D o).vtx (flip z)) = z.2.1.val :=
  extremity_edge o _ _

lemma tag_adj (z : Tag b i) :
    z.1.val.Adj ((labels D o).vtx z) ((labels D o).vtx (flip z)) := by
  rw [← mem_edgeSet,tag_pair]
  exact (tagged_edge z).2

lemma left (z : Tag b i) :
    (labels D o).side ((labels D o).col z) ((labels D o).vtx z) = true ↔
      (labels D o).vtx z ∈ (D ((labels D o).col z)).A :=
  decide_eq_true_iff

variable {D}

lemma right (h : Matches (i := i) b.P b.Q s.D D) (z : Tag b i) :
    (labels D o).side ((labels D o).col z) ((labels D o).vtx z) = false ↔
      (labels D o).vtx z ∈ (D ((labels D o).col z)).B := by
  have hv : (labels D o).vtx z ∈ verts z.1.val := mem_verts.mpr ⟨_,tag_adj D o z⟩
  rw [← h.union] at hv
  change decide (_ ∈ (D z.1).A) = false ↔ _ ∈ (D z.1).B
  rw [decide_eq_false_iff_not]
  exact ⟨(mem_union.mp hv).resolve_left,fun hh => disjoint_right.mp (h.disjoint z.1) hh⟩

lemma hub_pair (h : Matches (i := i) b.P b.Q s.D D) (z : Tag b i) :
    (labels D o).half (flip z) = (labels D o).half z := by
  have he := h.left z.1 _ _ (tag_adj D o z)
  have hh : (labels D o).side z.1 ((labels D o).vtx z) = true ↔
      (labels D o).side z.1 ((labels D o).vtx (flip z)) ≠ true := by
    simpa only [labels,ne_eq,decide_eq_true_eq] using he
  unfold Labels.half
  change ((!z.2.2) == (labels D o).side z.1 ((labels D o).vtx (flip z))) =
    (z.2.2 == (labels D o).side z.1 ((labels D o).vtx z))
  generalize (labels D o).side z.1 ((labels D o).vtx z) = u at *
  generalize (labels D o).side z.1 ((labels D o).vtx (flip z)) = v at *
  cases u <;> cases v <;> cases z.2.2 <;> simp_all

lemma move_vote (h : Matches (i := i) b.P b.Q s.D D) {j : b.BodyID}
    {l : UnitGroup} {x y : Bool} {z : Tag b i}
    (hz : z ∈ votes (labels D o) j l x y) :
    flip z ∈ votes (labels D o) j l x (!y) := by
  letI : DecidableEq b.BodyID := Classical.typeDecidableEq _
  letI : DecidableEq UnitGroup.{u} := Classical.typeDecidableEq _
  obtain ⟨_,hc,hg,hh,hd⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem_univ _,hc,hg,(hub_pair o h z).trans hh,congrArg Bool.not hd⟩

lemma no_loss (h : Matches (i := i) b.P b.Q s.D D) (j : b.BodyID) (l : UnitGroup) :
    loss (labels D o) j l = 0 := by
  refine sum_eq_zero fun x _ => ?_
  have he : (votes (labels D o) j l x true).card =
      (votes (labels D o) j l x false).card := by
    refine card_bij (fun z _ => flip z) (fun _ hz => move_vote o h hz) ?_ ?_
    · intro u _ v _ he
      simpa only [twice] using congrArg flip he
    · intro u hu
      exact ⟨flip u,move_vote o h hu,twice u⟩
  simp [diff,he]

end First
end LinearArboricity.Channel
