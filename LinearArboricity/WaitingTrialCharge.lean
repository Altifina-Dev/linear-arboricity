import LinearArboricity.WaitingTrialPad

/-! The auxiliary positions produce a charge of at most two at
precisely the permitted hubs. Padding contributes no charge. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project.Input
open Signs Splitting Links

variable {V U I : Type*} [Fintype V] [Fintype I] [Fintype U]
    {G F : SimpleGraph V} {T K : Finset V} {p : V → V → Bool}
    {Q : Finset (Option U)} {D : Input V I U}

noncomputable def extras (Q : Finset (Option U)) (v : U) :=
  univ.filter (fun a : Extra Q => a.1.val = v)

lemma extras_card (Q : Finset (Option U)) (v : U) :
    (extras Q v).card ≤ if some v ∈ Q then 2 else 0 := by
  split
  · rw [← Fintype.card_bool,← card_univ]
    refine card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) ?_
    intro a ha b hb he
    exact Prod.ext (Subtype.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)) he
  · next hn =>
    refine (card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)).le
    intro a ha
    apply hn
    rw [← (mem_filter.mp ha).2]
    exact a.1.property

abbrev Choice (D : Input V I U) (G : SimpleGraph V) (T : Finset V) (p : V → V → Bool)
    (Q : Finset (Option U)) := Term (D.Filled G T p) Q

def original (D : Input V I U) (G : SimpleGraph V) (T : Finset V) (p : V → V → Bool)
    (Q : Finset (Option U)) (i : I) : D.Choice G T p Q := .inl (.inl i)

omit [Fintype U] in
lemma original_injective : Function.Injective (D.original G T p Q) :=
  fun _ _ h => Sum.inl.inj (Sum.inl.inj h)

lemma partition {M : Type*} [AddCommMonoid M] (v : U) (f : D.Choice G T p Q → M) :
    ∑ i ∈ atHub ((D.pad G T p).outlet Q) v, f i =
      (∑ i ∈ atHub D.node v, f (D.original G T p Q i)) +
        ∑ i ∈ extras Q v, f (.inr i) := by
  rw [atHub,sum_filter,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [pad,outlet,atHub,extras,sum_filter,original]

lemma load (D : Input V I U) (G : SimpleGraph V) (T : Finset V) (p : V → V → Bool)
    (Q : Finset (Option U)) (v : U) :
    (atHub ((D.pad G T p).outlet Q) v).card ≤ (atHub D.node v).card + 2 := by
  have hh := partition (D := D) (G := G) (T := T) (p := p) (Q := Q) v (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at hh
  rw [hh]
  exact Nat.add_le_add_left ((extras_card Q v).trans (by split <;> decide)) _

lemma unpad (v : U) (z : D.Choice G T p Q → Bool) :
    |∑ i ∈ atHub D.node v, value (D.side i)*value (z (D.original G T p Q i))| ≤
      |∑ i ∈ atHub ((D.pad G T p).outlet Q) v,
        value ((D.pad G T p).coeff Q i)*value (z i)| + if some v ∈ Q then 2 else 0 := by
  rw [partition (D := D) (G := G) (T := T) (p := p) (Q := Q)]
  let g (i : Extra Q) := value i.2*value (z (.inr i))
  have hh : |∑ i ∈ extras Q v, g i| ≤ if some v ∈ Q then (2:ℤ) else 0 := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    have he (i) : |g i| = 1 := by
      cases h : i.2 <;> cases hz : z (.inr i) <;> norm_num [g,value,h,hz]
    simp only [he,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast extras_card Q v
  let a := ∑ i ∈ atHub D.node v, value (D.side i)*value (z (D.original G T p Q i))
  change |a| ≤ |a + ∑ i ∈ extras Q v, g i| + _
  exact (le_of_eq (congrArg abs (add_sub_cancel_right a _).symm)).trans
    ((abs_sub _ _).trans (add_le_add le_rfl hh))

end LinearArboricity.Terminal.Project.Input
