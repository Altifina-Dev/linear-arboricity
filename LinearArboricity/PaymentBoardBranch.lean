import LinearArboricity.PaymentBoardCourse

/-! Locating each coarse batch in its original branch. The kernel
set, depth and capacity of that branch are retained. The other
parts of the receiver may have changed since that split. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential Body

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

lemma history_at {G H L M L' M' : SimpleGraph V} {d q l z : ℕ} {m : ℝ} {S X Y : Finset V}
    {o : V → V → Bool} {a : V → V → ℕ} {ks : List ℕ} {T E R : Finset (Sym2 V)}
    {C J : Type*} {μ : J → V → ℝ} {w : J → ℝ} {cat : Finset V → V → V → C}
    {F : Fin ks.length → Finset (Sym2 V)}
    (h : Splitting.History G H S d m a o cat μ w L M X l q ks z T E L' M' Y R F)
    (he : E = T ∩ kernelSet H S) (i : Fin ks.length) :
    F i ⊆ T ∧ ∃ N W, Branch G H N S W d (ks.get i) (l+i.val+1)
      m a o (F i) (F i ∩ kernelSet H S) := by
  induction h with
  | stop => exact Fin.elim0 i
  | @step L M X l k u ks s T E P B Z L' M' X' R J _ _ _ div group _ ih =>
    have hu (j : Bool) : Z j ⊆ T := (div.counts j).subset.trans sdiff_subset
    have hk (j : Bool) : Z j ∩ E = Z j ∩ kernelSet H S := by
      rw [he,← inter_assoc,inter_eq_left.mpr (hu j)]
    cases i using Fin.cases with
    | zero =>
      rw [hk] at group
      exact ⟨hu true,_,_,group⟩
    | succ i =>
      obtain ⟨hh,N,W,h⟩ := ih (hk false) i
      rw [show l+1+i.val+1 = l+i.succ.val+1 by rw [Fin.val_succ]; omega] at h
      exact ⟨hh.trans (hu false),N,W,h⟩

namespace First

def full (b : Setup V) := b.G \ (b.L₀ ⊔ b.M₀)

noncomputable def virtual (b : Setup V) (i : b.Time) (j : b.BodyID) :=
  portion j.val (b.E i)

noncomputable def kernel (b : Setup V) (i : b.Time) := b.E i ∩ kernelSet b.H b.S

lemma sub_full (b : Setup V) : b.H ≤ full b := by
  unfold full
  rw [b.prepared.bundle.cover]
  exact le_sup_left

lemma branch (b : Setup V) (i : b.Time) :
    b.E i ⊆ edgeList (full b) ∧ ∃ N W, Branch b.G b.H N b.S W b.d (b.ks.get i) (i.val+1)
      (Splitting.target b.d) b.a b.o (b.E i) (kernel b i) := by
  have hh := history_at b.ready.history (by
    symm
    refine inter_eq_right.mpr ?_
    intro e he
    exact mem_list.mpr (edgeSet_mono (sub_full b) (mem_edgeFinset.mp (mem_filter.mp he).1))) i
  rw [zero_add] at hh
  exact hh

lemma front (b : Setup V) (i : b.Time) :
    Coarse.Front b.H b.S b.rank b.d (b.ks.get i) (b.E i) (kernel b i) :=
  (Coarse.ready_front b.ready b.prepared b.identity
    (by have := b.identity; have := b.transfer.cover.degree; omega) b.opening.order).2 i

lemma real_iff (b : Setup V) (i : b.Time) (e : Sym2 V) :
    e ∈ edgeList (b.real i) ↔ e ∈ edgeList b.H ∧ e ∈ b.E i := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [mem_list,mem_list]
    rfl

lemma real_sub (b : Setup V) (i : b.Time) : edgeList (b.real i) ⊆ edgeList b.H :=
  fun e he => ((real_iff b i e).mp he).1

lemma real_in (b : Setup V) (i : b.Time) : edgeList (b.real i) ⊆ b.E i :=
  fun e he => ((real_iff b i e).mp he).2

lemma real_kernel (b : Setup V) (i : b.Time) :
    edgeList (b.real i) ∩ kernelSet b.H b.S = kernel b i := by
  ext e
  rw [mem_inter,real_iff,kernel,mem_inter]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨(mem_filter.mp h.2).1,h.1⟩,h.2⟩⟩

lemma real_portion (b : Setup V) (i : b.Time) :
    portion b.H (edgeList (b.real i)) = b.real i := by
  ext u v
  rw [show (portion b.H (edgeList (b.real i))).Adj u v ↔
      b.H.Adj u v ∧ s(u,v) ∈ edgeList (b.real i) by rfl,mem_list,mem_edgeSet]
  exact and_iff_right_of_imp fun h => h.1

lemma unused (s : Position b i.val) (e : Sym2 V) (he : e ∈ edgeList (b.real i)) :
    e ∉ (s.L ⊔ s.M).edgeSet := by
  intro hh
  have h := s.ledger.cover e
  have hp := single_le_sum (f := fun j => count (b.real j) e)
    (fun _ _ => Nat.zero_le _) (show i ∈ Waiting.pending b.ks i.val by simp [Waiting.pending])
  dsimp only at hp
  rw [count_eq.mpr (mem_list.mp he)] at hp
  rw [count_eq.mpr hh] at h
  have hl := (count_le b.G e)
  rw [h] at hl
  have hu := (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hl)
  have he := (Nat.add_le_add_left hp (1 + count b.remainder e)).trans hu
  omega

end First
end LinearArboricity.Channel
