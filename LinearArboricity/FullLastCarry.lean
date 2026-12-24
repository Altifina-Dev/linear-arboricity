import LinearArboricity.FullSocketFill
import LinearArboricity.RoundStep

/-! Once classes are separated, sockets need only occupy the
unfilled positions. At every further split the total number of
unfilled positions at a vertex can only increase. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential Sockets

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y m z c : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]
    {σ : Spec V} {S : Bag V} {R : I → Bag V}

variable {J : Type u} {H : I → SimpleGraph V} {C : I × Bool → SimpleGraph V}
    {l : Labels U J I V} {w : U → Bool}

def SocketRoom (σ : Spec V) (S : Bag V) (H : I → SimpleGraph V)
    (n : I → V → ℕ) (k : ℕ) :=
  ∃ R : I → Bag V, Distribution S R ∧ (∀ j, Separate σ (R j)) ∧
    ∀ j v, (H j).degree v + n j v + (row σ (R j) v).card ≤ 2*k

noncomputable abbrev marks (l : Labels U J I V) (j : I) (v : V) :=
  (Turn.rows l j v).card

omit [Fintype I] [Fintype V] in
lemma marks_branch (l : Labels U J I V) (w : U → Bool) (j : I) (v : V) :
    marks (l.branch w) (j,false) v + marks (l.branch w) (j,true) v = marks l j v := by
  have he (t : Bool) : Turn.rows (l.branch w) (j,t) v =
      Balance.piece (Turn.rows l j v) w t := by
    ext x
    simp [Turn.rows,Labels.branch,Balance.piece,and_assoc,and_comm]
  unfold marks
  rw [he,he,Balance.piece_count]

omit [Fintype I] in
lemma SocketRoom.split {N : I → V → ℕ} {M : I × Bool → V → ℕ}
    (h : SocketRoom σ S H N (2*k))
    (hf : ∀ j v, (C j).degree v + M j v ≤ 2*k)
    (hd : ∀ j v, (C (j,false)).degree v + (C (j,true)).degree v ≤ (H j).degree v)
    (hn : ∀ j v, M (j,false) v + M (j,true) v ≤ N j v) :
    SocketRoom σ S C M k := by
  obtain ⟨R,hR,hs,hh⟩ := h
  let f (j : I) (t : Bool) (v : V) := 2*k - ((C (j,t)).degree v + M (j,t) v)
  have hc (j v) : (row σ (R j) v).card ≤ ∑ t, f j t v := by
    rw [Fintype.sum_bool]
    unfold f
    have := hh j v
    have := hd j v
    have := hn j v
    omega
  choose Q hQ ht hu using fun j => Sockets.fill (hs j) (hc j)
  refine ⟨_,hR.map hQ,fun j => ht _ j.2,?_⟩
  rintro ⟨j,t⟩ v
  have hl := hu j t v
  have := hf (j,t) v
  unfold f at hl
  change (C (j,t)).degree v + M (j,t) v + (row σ (Q j t) v).card ≤ 2*k
  omega

omit [Fintype I] in
lemma SocketRoom.branch (h : SocketRoom σ S H (marks l) (2*k))
    (hf : Turn.Capacity (l.branch w) C k)
    (hs : ∀ j, C j ≤ H j.1)
    (hu : ∀ j x y, (C (j,false)).Adj x y → ¬(C (j,true)).Adj x y) :
    SocketRoom σ S C (marks (l.branch w)) k := by
  refine h.split hf ?_ (fun j v => (marks_branch l w j v).le)
  intro j x
  have ha (j : I × Bool) : (C j).neighborFinset x ⊆ (H j.1).neighborFinset x :=
    fun _ hy => (mem_neighborFinset _ _ _).mpr (hs j ((mem_neighborFinset _ _ _).mp hy))
  have hd : Disjoint ((C (j,false)).neighborFinset x) ((C (j,true)).neighborFinset x) :=
    disjoint_left.mpr fun y h₁ h₂ =>
      hu j x y ((mem_neighborFinset _ _ _).mp h₁) ((mem_neighborFinset _ _ _).mp h₂)
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree,← card_union_of_disjoint hd]
  exact card_le_card (union_subset (ha _) (ha _))

namespace RoundBoard

theorem descend (p : RoundBoard b i s A D n (2*k) r z m I U)
    {r' z' m' : ℕ} (q : RoundBoard b i s A D n k r' z' m' (I × Bool) U)
    (h : SocketRoom σ S p.graph (marks p.labels) (2*k))
    (hs : ∀ j, q.graph j ≤ p.graph j.1)
    (w : U → Bool) (hw : q.labels = p.labels.branch w) :
    SocketRoom σ S q.graph (marks q.labels) k := by
  rw [hw]
  refine h.branch (by rw [← hw]; exact q.capacity) hs ?_
  intro j x y h₁ h₂
  have he := q.exposed.unique (j,false) (j,true) s(x,y)
    ((q.mem _ _).mp h₁) ((q.mem _ _).mp h₂)
  exact Bool.false_ne_true (Prod.mk.inj he).2

end RoundBoard

end LinearArboricity.Channel
