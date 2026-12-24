import LinearArboricity.PaymentBranch
import LinearArboricity.WaitingStart

/-! The estimates of (S3) are initialized simultaneously on every
group left by the coarse splits, including the remainder. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Coarse
open Splitting Potential Scale

universe u

variable {V : Type u} [Fintype V] {d k r l u : ℕ} {m α : ℝ} {M G H L W : SimpleGraph V}
    {X U Z : Finset V} {P : Finset (SimpleGraph V)} {o : V → V → Bool}
    {T E Y S : Finset (Sym2 V)} {rank : V → ℕ} {a : V → V → ℕ}
    {x y : V} {i j b : Bool} {e : Sym2 V}
    {A : Type*} [Fintype A] {μ : A → V → ℝ} {N : A → ℝ}
    {B : Finset ↥S} {F : Bool → Finset (Sym2 V)}
    {s : ℕ} {ks : List ℕ} {R : Finset (Sym2 V)} {J : Fin ks.length → Finset (Sym2 V)}
    {L' M' : SimpleGraph V} {X' : Finset V}

omit [Fintype A]

theorem guards (h : Splitting.History G H U d m a o (tagCat P (flags rank)) μ N
    L M X l k ks s T E L' M' X' R J)
    (hb : Body.Bundle W d P H) (hw : H ≤ G)
    (hd : Pool.Large d) (hr : Transfer.Large r d)
    (ht : T ⊆ edgeList W) (he : E = T ∩ kernelSet H U)
    (hx : Off H T E d k X) (hl : (l:ℝ) + ks.length ≤ 4 * log d) :
    Guard H U X' d s R ∧ ∀ j, Guard H U X' d (ks.get j) (J j) := by
  induction h with
  | @stop L M X l k T E lo _ h _ =>
    have hp := hr.pos
    simp only [List.length_nil,Nat.cast_zero] at hl
    exact ⟨guard h he hd hr (by omega) hx (by linarith only [hl,hp])
      (p := 0) (by simp; positivity) hw (by simp),fun j => Fin.elim0 j⟩
  | @step L M X l k u ks s T E S B Y L' M' X' R J hs h hm div group tail ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one] at hl
    have hu (j : Bool) : Y j ⊆ T := (div.counts j).subset.trans sdiff_subset
    have hk (j : Bool) : Y j ∩ E = Y j ∩ kernelSet H U := by
      rw [he, ← inter_assoc, inter_eq_left.mpr (hu j)]
    have hb' := off_child hb hw ht h.directed (le_sup_right.trans hm.sub) hs div hx
    obtain ⟨h0,h1⟩ := ih ((hu false).trans ht) (hk false) (hb' false)
      (by rw [Nat.cast_add,Nat.cast_one]; linarith only [hl])
    refine ⟨h0,?_⟩
    intro j
    cases j using Fin.cases with
    | zero =>
      have hp := hr.pos
      refine guard group (hk true) hd hr hs.minimum (hb' true) ?_ (p := ks.length)
        ?_ hw (gain tail)
      · rw [Nat.cast_add,Nat.cast_one]
        linarith only [hl,hp,Nat.cast_nonneg (α := ℝ) ks.length]
      · linarith only [hl,Nat.cast_nonneg (α := ℝ) l]
    | succ j => exact h1 j

variable {θ ρ : ℝ} {D : Finset (Finset V)} {q : ℕ}

theorem ready_guards (h : ReadyGroups G L M H D P U X q d ks s a rank o L' M' X' R J)
    (hb : Body.Prepared G L M H P d ρ θ)
    (hd : Pool.Large d) (hr : Transfer.Large r d)
    (hg : G.IsRegularOfDegree d) (hi : Cover.Initial G D d L M X)
    (he : d = 2*q+1) (hs : Stage.Schedule (Stage.minimum d) q ks s) :
    Guard H U X' d s R ∧ ∀ j, Guard H U X' d (ks.get j) (J j) := by
  have hh : H ≤ G \ (L ⊔ M) := by
    rw [hb.bundle.cover]
    exact le_sup_left
  have hw : H ≤ G := fun _ _ he => (hh he).1
  refine guards h.history hb.bundle hw hd hr (Subset.refl _) ?_ ?_ ?_
  · symm
    refine inter_eq_right.mpr ?_
    intro e he
    exact mem_list.mpr (edgeSet_mono hh (mem_edgeFinset.mp (mem_filter.mp he).1))
  · intro x
    exact (Waiting.initial_neighbors hd hg hi ((portion_sub _ _).trans hw)
      (Waiting.root_cost hd he) x).trans (le_add_of_nonneg_right (by norm_num))
  · rw [Nat.cast_zero,zero_add]
    refine hs.length.trans (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (by norm_num))
    · have hp := hr.cover.degree
      exact_mod_cast (show 0 < q by omega)
    · exact_mod_cast (show q ≤ d by omega)

end LinearArboricity.Payment.Coarse
