import LinearArboricity.WaitingHalveTests

/-! The retained lower bound can be carried as a numerical invariant
at every cost, without recording the ancestral scores. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Fragments Links Scale Body Scores Directions

universe u

variable {V J W R I : Type u} [Fintype R] [Fintype W] [Fintype J] [Fintype V]
    [Fintype I] {G : SimpleGraph V} {k d K c : ℕ} {task : J → Task V k}
    {limit q t low η : ℝ} {L : W → SimpleGraph V} {tags : J → W → V → Finset I}
    {loc : I → W × V} {i : W} {B : Finset J} {v : V} {z : I → Bool} {part : I → Bool}
    {T : Finset (W × V)} {p : W × V → W × V → Bool}
    {sample : W → Qualified G task d limit → Finset V}
    {name : I → R} {bit : I → Bool}

noncomputable def residual (d c : ℕ) := margin d c - 2*(d:ℝ)^(0.9:ℝ)

lemma residual_start (d c : ℕ) : residual d c ≤ margin d c := sub_le_self _ (by positivity)

lemma residual_step (d : ℕ) (hc : 2 ∣ c) :
    residual d c / 2 - (d:ℝ)^(0.9:ℝ) = residual d (c/2) := by
  have hh : (2:ℝ)*(↑(c/2:ℕ):ℝ) = c := by exact_mod_cast Nat.mul_div_cancel' hc
  unfold residual margin
  linarith only [congrArg (fun x : ℝ => x*demand d) hh]

lemma residual_final (h : Pool.Large d) (hd : Transfer.Large K d) :
    demand d ≤ residual d 2 := by
  unfold residual margin
  rw [← unit_ninety]
  norm_num only [Nat.cast_ofNat]
  linarith only [demand_lower h hd,pow_nonneg (unit_pos hd).le 90]

omit [Fintype W] [Fintype I] in
lemma Saved.relax {a : ℝ} (h : Saved L tags T p part sample low) (ha : a ≤ low) :
    Saved L tags T p part sample a :=
  ⟨h.active,h.support,fun _ _ => ha.trans (h.score _ _),h.returning⟩

omit [Fintype W] [Fintype I] in
lemma reads_child (i : W) (B : Qualified G task d limit) (b : Bool) :
    reads (branchTags tags z) (copySample sample) ((i,b),B) =
      (reads tags sample (i,B)).filter fun e => z e = b := by
  ext e
  simp [reads,copySample,selected,branch_marks]
  aesop

omit [Fintype W] [Fintype I] in
lemma HalfTests.next (h : HalfTests tags sample part z) (hu : Distinct tags)
    (i : W) (B : Qualified G task d limit) (b : Bool) :
    |(∑ v ∈ sample i B, localScore (branchTags tags z) part B.val (i,b) v) -
      (∑ v ∈ sample i B, localScore tags part B.val i v)/2| ≤ (d:ℝ)^(0.9:ℝ) := by
  have hh := Scores.OK.split h (i,B) b
  rw [← reads_child,reads_sum (branch_distinct hu z),reads_sum hu] at hh
  exact hh

omit [Fintype I] in
theorem Saved.next {C : W → Bool → SimpleGraph V} (h : Saved L tags T p part sample (residual d c))
    (hu : Distinct tags) (hx : HalfTests tags sample part z)
    (hs : ∀ i b, C i b ≤ L i) (hc : 2 ∣ c) :
    Saved (nextGraph C) (branchTags tags z) (duplicate T) (copyParts p)
      part (copySample sample) (residual d (c/2)) := by
  refine ⟨?_,fun i => h.support i.1,?_,?_⟩
  · rintro ⟨i,b⟩ B v hv
    exact mem_filter.mpr ⟨mem_univ _,h.active _ _ _ hv⟩
  · rintro ⟨i,b⟩ B
    rw [← residual_step d hc]
    exact (sub_le_iff_le_add.mpr (by
      have hh := (abs_le.mp (hx.next hu i B b)).1
      change _ ≤ (∑ v ∈ sample i B, localScore (branchTags tags z) part B.val (i,b) v) + _
      linarith only [hh,h.score i B]))
  · rintro ⟨i,b⟩ B v hv u hh
    exact h.returning i B v hv u (returning_mono hh (hs i b) (branch_present b))

end LinearArboricity.Terminal.Project
