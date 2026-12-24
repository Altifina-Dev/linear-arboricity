import LinearArboricity.WaitingHalveBudget

/-! Conditional on the real split and its bounded label counts, one
choice of signs passes every sample, scalar, pair and cut test. -/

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

def HalfTests (tags : J → W → V → Finset I)
    (sample : W → Qualified G task d limit → Finset V) (part : I → Bool) (z : I → Bool) :=
  Scores.OK (reads tags sample) (fun _ => vector part) (fun _ => (d:ℝ)^(0.9:ℝ)) z

omit [Fintype I] in
lemma Saved.test (h : Saved L tags T p part sample low) (hs : Subjects task d q t)
    (ht : Room tags task c) (hu : Distinct tags) (hd : Transfer.Large K d)
    (hk : Transfer.r0*12+6 ≤ K) (hG : ∀ v, G.degree v ≤ d)
    (hc : 2*c ≤ L2 d) (hl : limit ≤ 2*d)
    (hn : Law tags name c k (fun _ => 12) ((d:ℝ)^K)) (bit : I → Bool) :
    Checked d (fun x => HalfTests tags sample part (readBit name bit x)) := by
  let F : Query W G task d limit → Finset J := selected
  have hh (a : Query W G task d limit) (e) (he : e ∈ reads tags sample a) :
      ∃ j ∈ F a, e ∈ Fragments.tagsAt tags j := by
    obtain ⟨v,_,he⟩ := mem_biUnion.mp he
    obtain ⟨j,hj,hv⟩ := mem_biUnion.mp he
    exact ⟨j,hj,Fragments.mem_tagsAt.mpr ⟨_,_,hv⟩⟩
  have hb (a : Query W G task d limit) : ∑ _j ∈ F a, (12:ℝ) ≤ Scores.unit d ^ 3 := by
    refine le_trans (sum_le_sum (s := F a) (fun j _ =>
      show 12 ≤ lastCap d (fun _ : J => False) j by
        simpa [lastCap] using law_cap hs.large)) ?_
    exact total_cap (F := F) hd (fun a => qualify_size a.2.property hs hl) _ _
  have row a := Scores.small hd (Nat.cast_nonneg (α := ℝ) (reads tags sample a).card)
    (h.read_size hs ht hu hd hc hl a) (hb a) (unit_ninety d).le
  have hj := query_rows hs hd hk hG (hn.fits hs).1 hl
  have hu' := Real.exp_le_exp.mpr (le_self_pow₀ (unit_one hd) (by decide : 2 ≠ 0))
  exact schedule hn hu bit (expense hd) hh (fun j => (hj j).trans hu')
    (fun _ e _ => by cases he : part e <;> simp [vector,he])
    (fun i => (row i).nonneg) (fun i => (row i).tail) (fun i => (row i).lower)
    (fun i => (row i).width)

omit [Fintype I] in
theorem Saved.select_signs (h : Saved L tags T p part sample low) (hs : Subjects task d q t)
    (ht : Room tags task c) (hu : Distinct tags) (hd : Transfer.Large K d)
    (hk : Transfer.r0*12+6 ≤ K) (hG : ∀ v, G.degree v ≤ d)
    (hc : 2*c ≤ L2 d) (hl : limit ≤ 2*d) (hm : (K:ℝ) ≤ L2 d^2000)
    (hn : Law tags name c k (fun _ => 12) (8*(d:ℝ)^3)) (bit : I → Bool) (X : Finset V)
    (hlim : Limited tags name 12)
    (hw : ∀ i j, ∑ v, ((tags j i v).card : ℝ) ≤ 4*c*Body.weight d (task j).J) :
    ∃ x, LevelTests task d q t c X tags name bit x ∧
      HalfTests tags sample part (readBit name bit x) ∧
      Families tags name bit (fun j => Body.weight d (task j).J) c 12 ⌊L2 d^25⌋₊ x := by
  have h' := law_widen hd hk hn
  have hb := fun _ : J => law_cap hs.large
  have hr := h'.regime hs hb (by positivity) (width_power hs.large hm)
  have hpools := hs.large
  have hp := hpools.regular.pos
  have he (j) : d ≤ Body.weight d (task j).J * L4 d := by
    have hu := (div_le_iff₀ (pow_pos hp _)).mp ((hs.sites j).expander.lower hpools.regular)
    have hw' := (div_nonneg hpools.regular.dpos.le (pow_nonneg hp.le 24)).trans
      ((hs.sites j).expander.lower hpools.regular)
    exact hu.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hpools.regular.one
      (by decide : 24 ≤ 5000)).trans hpools.separate) hw')
  have hf := h'.allFamilies bit hpools hr (fun j => (hs.sites j).size) hs.overlap
    (h'.fits hs).1 (Nat.floor_le (pow_nonneg hp.le 25)) hlim (by norm_num)
    (fun _ => le_rfl) ht.tags hw he
  exact h'.five hs X bit hb hr ht.tags (h.test hs ht hu hd hk hG hc hl h' bit) hf

end LinearArboricity.Terminal.Project
