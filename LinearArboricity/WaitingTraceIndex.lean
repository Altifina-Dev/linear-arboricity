import LinearArboricity.WaitingJointly

/-! A finite index for all potentially monochromatic short cycles. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Trace
open LocalLemma Sampling Sequence Directions Board

variable {V F : Type*} {G : SimpleGraph V} {P Q : Sequence G}
    {B : Board G F} {l t N : ℕ} {x : F → Bool} {c : Bool}

def Cycle (l N : ℕ) (P : Sequence G) :=
  4*l < P.len ∧ P.len ≤ N ∧ P.atV P.len = P.atV 0

def Index (B : Board G F) (l N : ℕ) :=
  {z : Bool × Codes N (Cycle (G := G) l N) //
    ∃ x, B.runs x z.1 (rep z.2) (rep z.2).len}

noncomputable instance [Fintype V] : Fintype (Index B l N) := by
  unfold Index
  infer_instance

namespace Index

def clr (i : Index B l N) := i.val.1
noncomputable def path (i : Index B l N) := rep i.val.2
noncomputable def reads (i : Index B l N) := seen (B.label i.path) i.path.len
def bad (i : Index B l N) (x : F → Bool) := B.runs x i.clr i.path i.path.len

lemma cycle (i : Index B l N) : Cycle l N i.path := rep_bad _

lemma eq (i j : Index B l N) (hc : i.clr = j.clr) (hn : i.path.len = j.path.len)
    (he : ∀ k, k ≤ i.path.len → i.path.atV k = j.path.atV k) : i = j :=
  Subtype.ext (Prod.ext hc (rep_eq i.val.2 j.val.2 hn he))

lemma size (i : Index B l N) : i.reads.Nonempty ∧ i.reads.card ≤ N :=
  ⟨⟨B.label i.path 0,mem_image_of_mem _ (mem_range.mpr
    ((Nat.zero_le _).trans_lt i.cycle.1))⟩,
    card_image_le.trans ((card_range _).le.trans i.cycle.2.1)⟩

lemma depends (i : Index B l N) (x y : F → Bool) (he : ∀ f ∈ i.reads, x f = y f) :
    i.bad x ↔ i.bad y := by
  unfold bad runs
  exact forall_congr' fun j => forall_congr' fun hj => by
    rw [he _ (mem_image_of_mem _ (mem_range.mpr hj))]

lemma complete (hp : Cycle l N P) (hc : B.runs x c P P.len) :
    ∃ i : Index B l N, i.bad x := by
  let j : Codes N (Cycle (G := G) l N) := ⟨encode N P,P,hp,rfl⟩
  obtain ⟨hn,he⟩ := encode_injective (rep_bad j).2.1 hp.2.1 (rep_encode j)
  have hu : B.runs x c (rep j) (rep j).len := by
    intro k hk
    have hh := edge_agree he hk
    rw [Board.label,hh]
    exact hc k (hk.trans_eq hn)
  exact ⟨⟨(c,j),x,hu⟩,hu⟩

end Index
end LinearArboricity.Terminal.Trace
