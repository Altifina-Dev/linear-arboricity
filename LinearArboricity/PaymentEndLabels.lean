import LinearArboricity.PaymentEndSupply
import LinearArboricity.TurnRecord
import LinearArboricity.WaitingHalveCapacity

/-! The terminal positions use the tag type itself. Ordinary real
incidences no longer occupy labels in this type. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel.Labels

open Fragments Payment Terminal.Project

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    (l : Labels U J I V) {H : I → SimpleGraph V} {k : ℕ}

noncomputable def tags (j : J) (i : I) (v : V) :=
  univ.filter fun z => l.col z = j ∧ l.grp z = i ∧ l.vtx z = v

def location (z : U) := (l.grp z,l.vtx z)
def flag (z : U) := l.side (l.col z) (l.vtx z)

section
omit [Fintype I] [Fintype J] [Fintype V]

lemma mem_tags {j : J} {i : I} {v : V} {z : U} :
    z ∈ l.tags j i v ↔ l.col z = j ∧ l.grp z = i ∧ l.vtx z = v := by simp [tags]

lemma position (j : J) (i : I) (v : V) (z : U) (hz : z ∈ l.tags j i v) :
    l.location z = (i,v) := Prod.ext ((l.mem_tags.mp hz).2.1) ((l.mem_tags.mp hz).2.2)

lemma distinct : Distinct l.tags := by
  intro j i v j' i' v' z h h'
  obtain ⟨rfl,rfl,rfl⟩ := l.mem_tags.mp h
  exact l.mem_tags.mp h'

lemma counts : Endgame.multiplicity l.tags = number l := by
  funext j i v
  exact (pile_size l j i v).symm

lemma branch_tags (w : U → Bool) : (l.branch w).tags = branchTags l.tags w := by
  funext j x v
  rcases x with ⟨i,a⟩
  ext z
  simp [tags,branchTags,Labels.branch]
  tauto

end

omit [Fintype I] [Fintype J] in
lemma bundle (j : J) (i : I) :
    Terminal.Project.bundle l.tags j i = Turn.cols l i j := by
  ext z
  simp [Terminal.Project.bundle,tags,Turn.cols,and_comm]

omit [Fintype I] [Fintype J] in
lemma diff (j : J) (i : I) :
    Terminal.Project.diff (Terminal.Project.bundle l.tags j i) l.flag = Turn.tilt l j i := by
  rw [l.bundle]
  rfl

omit [Fintype J] in
lemma space (h : Turn.Capacity l H k) : Terminal.Project.Space (sheets H) l.location k := by
  rintro ⟨i,v⟩
  have he : Terminal.Project.pile l.location (i,v) = Turn.rows l i v := by
    ext z
    simp [Terminal.Project.pile,location,Turn.rows]
  rw [he]
  refine le_trans (Nat.add_le_add_right ?_ _) (h i v)
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro y hy
    exact (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hy).2
  · intro y hy z hz h
    exact Prod.ext (((mem_neighborFinset _ _ _).mp hy).1.symm.trans
      ((mem_neighborFinset _ _ _).mp hz).1) h

lemma room {K d r : ℕ} {D : J → Task V K} {q t : ℝ} {M : J → V → ℕ}
    (h : Turn.Capacity l H k) (p : Book D M d q t (number l) k r) : Fragments.Room l.tags D k := by
  refine (l.space h).room l.distinct l.position ?_
  intro j i v hv
  apply card_eq_zero.mp
  rw [← show (Channel.pile l j i v).card = (l.tags j i v).card from pile_size l _ _ _,
    (h.room p).tags j i v hv,card_empty]

end LinearArboricity.Channel.Labels
