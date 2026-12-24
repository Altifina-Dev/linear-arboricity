import LinearArboricity.RoundSchedule

/-! Each of the two oriented bins contributes at most one
critical edge. Fix the schedule before doing any transfers. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

open Separation

variable {m z : ℕ} {Z : Finset V}


namespace RoundBoard

theorem start {p : Board b i s A D n k r y I U}
    (a : Sharp p) {F : I → SimpleGraph V} (hm : Middle p F 1)
    (hk : k = Payment.sep b.w i.val) (hl : 20000 ≤ log k) :
    ∃ f, Scheduled (enter a) (enter a).graph F p.X ∅ f := by
  have hc (j : I) (x : V) :
      (critical ((enter a).graph j) (F j) b.S p.X b.rank (girth b.d) x).card ≤ 2 := by
    have hu := Nat.add_le_add (hm.bins j x false) (hm.bins j x true)
    rw [flag_card (p.real j) (p.directed j),flag_card (p.real j) (p.directed j),
      Balance.piece_count] at hu
    exact hu
  have hd (j : I) (x : V) : ((enter a).graph j).degree x ≤ 2*k :=
    (Nat.le_add_right _ _).trans ((enter a).capacity j x)
  choose f hf using fun j => (pair_conflicts (hc j) (hd j)).schedule hl
  refine ⟨f,by simp [enter],Recent.zero _,hm.inside,hc,?_,fun _ => le_rfl,
    fun _ _ ht => (Nat.not_lt_zero _ ht).elim,?_⟩
  · rw [← hk]
    exact hf
  intro j x
  refine (card_le_card ?_).trans (hc j x)
  intro v hv
  obtain ⟨hv,hx⟩ := mem_inter.mp hv
  exact mem_filter.mpr ⟨hv,Or.inr (Or.inr hx)⟩

end RoundBoard

end LinearArboricity.Channel
