import LinearArboricity.WaitingDartFamily

/-! Fragment choices expressed on the loose positions at the ends
of real passages, including the auxiliary edges. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Scale Transfer Sequence Directions Trace Signs LocalLemma Sampling

universe u

variable {V W E : Type u} {J U I : Type*} [Fintype W] [Fintype V] [Fintype E] [Fintype J]
    [Fintype I] {G : SimpleGraph W} {d K k : ℕ} {raw : Sym2 W → E}
    {P : V → J} {w : J → ℝ} {key : I → E}
    {node : I → Option V} {coeff : I → Bool}

structure Positions (node : I → Option V) (coeff : I → Bool) (key : I → E)
    (P : V → J) (w : J → ℝ) (k d : ℕ)
    (G : SimpleGraph W) (raw : Sym2 W → E) (U : Type*)
    (label : E → Label E) (sign : E → Bool) : Prop where
  free : ∀ i, (univ.filter fun j => node j = none ∧ label (key j) = i).card ≤ 2
  cost : ∀ j, ∀ z : Label E → Bool,
    ∑ v ∈ univ.filter (fun v => P v = j),
      |signed node coeff key (fun e => sign e == z (label e)) v| ≤
        2*(fee k (d^3) (blockSize d 50) (w j) (hubThreshold d):ℤ)
  size : ∀ i, (univ.filter fun e => label e = i).card ≤ 2*blockSize d 100^2+6*d^3+1
  localSize : ∀ i v, (((atHub node v).filter fun j => label (key j) = i).card:ℝ) ≤ L2 d ^ 600
  familySize : ∀ i U, SeparatedBy node key U →
    ((univ.filter fun j => (∃ v ∈ U, node j = some v) ∧ label (key j) = i).card:ℝ) ≤ L2 d ^ 600
  tests : ∀ (B : Board G (Label E)) (R : Raw B E U (blockSize d 500) (d^(r0*12))),
    R.id = raw → (∀ e ∈ G.edgeSet, B.sign e = label (raw e)) →
    DirectTests fair (fun x => ∀ c, Girth (B.graph x c) (d^5)) (traceCost d) (d^5)

omit [Fintype J] in
lemma group_hubs (P : V → J) (a j : J) :
    hubs (isHub (E := E)) (Sum.elim P (fun _ => a)) j =
      (univ.filter fun v => P v = j).image Sum.inl := by
  ext v
  cases v <;> simp [hubs,isHub]

theorem positions [Nonempty J] (U : Type*) (hd : Transfer.Large K d) (hk : r0*12+6 ≤ K)
    (hdeg : ∀ v, G.degree v ≤ 4) (route : Routes G raw (d^(r0*12)))
    (hu : ∀ v, (atHub node v).card ≤ d^K)
    (hs : ∀ v, ∑ i ∈ atHub node v, value (coeff i) = 0)
    (hw : ∀ j, 0 ≤ w j) (hP : ∀ j, (univ.filter fun v => P v = j).card ≤ k)
    (hu' : ∀ v, ((atHub node v).card:ℝ) ≤ 2*w (P v))
    (hf : ∀ e, (univ.filter fun i => key i = e).card ≤ 2)
    (hg : Girth G (blockSize d 1000)) :
    ∃ label sign, Positions node coeff key P w k d G raw U label sign := by
  obtain ⟨p⟩ := layout hf
  let a := Classical.arbitrary J
  let P' : Place V E → J := Sum.elim P fun _ => a
  have he (v) : degree (p.ends node) univ (.inl v) = (atHub node v).card := by
    rw [p.number,filter_true_of_mem (fun _ _ => mem_univ _)]
  have he' (v) : degree (p.ends node) univ v ≤ d^K := by
    cases v with
    | inl v => exact (he _).trans_le (hu _)
    | inr v => exact (p.one node _ _ id).trans (show 0 < d^K from pow_pos (by have := hd.cover.degree; omega) _)
  have hz (v) (hv : isHub v) : (degree (p.ends node) univ v : ℝ) ≤ 2*w (P' v) := by
    cases v with
    | inl v => rw [he]; exact hu' _
    | inr v => exact False.elim hv
  have hh (j) : (hubs isHub P' j).card ≤ k := by
    rw [show P' = Sum.elim P (fun _ => a) from rfl,group_hubs]
    exact card_image_le.trans (hP _)
  obtain ⟨label,sign,c⟩ := construct U hd hk hdeg route (fun _ _ => mem_univ _) he'
    (p.balanced node coeff hs) hw hh hz hg
  refine ⟨label,sign,fun i => (p.loose_le node label i).trans (c.free (p.one node _) i),
    ?_,c.size,?_,?_,c.tests⟩
  · intro j z
    have hc := c.cost j z
    rw [show P' = Sum.elim P (fun _ => a) from rfl,group_hubs,
      sum_image Sum.inl_injective.injOn] at hc
    exact le_trans (le_of_eq (sum_congr rfl fun v _ => congrArg abs
      (p.sum node coeff (fun e => sign e == z (label e)) v).symm)) hc
  · intro i v
    have hh := c.localSize i (.inl v)
    rw [p.number] at hh
    simp only [mem_filter,mem_univ,true_and] at hh
    refine le_trans (Nat.cast_le.mpr hh) ?_
    push_cast
    exact links_tag hd
  · intro i U hU
    have hh := c.familySize i _ (p.separates hU univ)
    rw [p.family_count] at hh
    simp only [mem_filter,mem_univ,true_and] at hh
    refine le_trans (Nat.cast_le.mpr hh) ?_
    push_cast
    exact links_tag hd

end LinearArboricity.Terminal.Links
