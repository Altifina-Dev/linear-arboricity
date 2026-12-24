import LinearArboricity.PrimeHalveEven

/-! No defect can occur in a closed component. The positions
in the component form a multiple of four at each ordinary slot,
and exactly half of each hub's coefficients are negative. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.Project.Level
open Signs Splitting Links Fragments

universe u

variable {V I J W : Type u} [Fintype V] [Fintype I] [Fintype W] [Fintype J]
    {D : Input (W × V) I (J × W)} {L : W → SimpleGraph V} {T : Finset (W × V)} {p : W × V → W × V → Bool}
    {c k d : ℕ}

noncomputable def ordinary (V J W : Type u) [Fintype W] [Fintype V] :
    Finset (Node V J W) := univ.image Sum.inl

omit [Fintype J] in
lemma positions_real (e : RealEdge (sheets L)) :
    positions (ends D L T p c) (ordinary V J W) (.inl e) = 2 := by
  rw [positions,ordinary,sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
  simp [inc,ends,sum_add_distrib]

omit [Fintype J] in
lemma positions_label (i : I) :
    positions (ends D L T p c) (ordinary V J W) (.inr (.inl i)) = 1 := by
  rw [positions,ordinary,sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
  simp [inc,ends]

variable {S : Finset (Inputs D L T p c)}
    (z : Component (ends D L T p c) univ S)
    (hf : ∀ v, Incident (ends D L T p c) S v → ¬free v)

include z in
omit [Fintype J] in
lemma hub_zero (hb : ∀ u, ∑ i ∈ atHub D.node u, value (D.side i) = 0) (u : J × W) :
    ∑ e ∈ S, contribution (ends D L T p c) (polarity D L T p c) (.inr (.inl u)) e true = 0 := by
  let v : Node V J W := .inr (.inl u)
  by_cases hv : Incident (ends D L T p c) S v
  · have hh := at_hub (D := D) (L := L) (T := T) (p := p) (c := c) u (fun _ => true)
    refine Eq.trans (sum_subset z.inside ?_) (hh.trans (by simpa [value] using hb u))
    intro e he hn
    have hu (b) : ends D L T p c e b ≠ .inr (.inl u) :=
      fun ha => hn (z.closed v hv _ he b ha)
    simp [contribution,hu]
  · refine sum_eq_zero fun e he => ?_
    have hu (b) : ends D L T p c e b ≠ .inr (.inl u) := fun ha => hv ⟨e,he,b,ha⟩
    simp [contribution,hu]

include hf in
lemma coefficient {e : Inputs D L T p c} (he : e ∈ S) :
    ∑ u, contribution (ends D L T p c) (polarity D L T p c) (.inr (.inl u)) e true =
      (if positions (ends D L T p c) (ordinary V J W) e = 1 ∧ factor (polarity D L T p c) e = -1
        then 1 else 0) -
      (if positions (ends D L T p c) (ordinary V J W) e = 1 ∧ factor (polarity D L T p c) e = 1
        then 1 else 0) := by
  have hh := hf _ ⟨e,he,true,rfl⟩
  rcases e with e|i|a
  · simp [positions_real,contribution,ends]
  · cases h : D.node i with
    | none => exact (hh (by simp [free,hub,ends,outlet,h])).elim
    | some u =>
      cases hs : D.side i <;>
        norm_num [positions_label,contribution,ends,polarity,outlet,h,value,hs,factor] <;> simp
  · exact (hh rfl).elim

include z hf in
theorem component_positive (h : Within D (sheets L) T p c) (hc : 4 ∣ c)
    (hb : ∀ u, ∑ i ∈ atHub D.node u, value (D.side i) = 0) :
    ∏ e ∈ S, factor (polarity D L T p c) e = 1 := by
  have hh : Closed (ends D L T p c) (polarity D L T p c) S (ordinary V J W) := by
    constructor
    · rintro (e|i|a) he
      · exact .inr ⟨positions_real e,rfl⟩
      · exact .inl (positions_label i)
      · exact (hf _ ⟨_,he,true,rfl⟩ rfl).elim
    · have hq := sum_congr (s₁ := S) rfl (fun _ he => coefficient hf he)
      rw [sum_comm] at hq
      simp only [hub_zero z hb,sum_const_zero,sum_sub_distrib,← sum_filter,
        sum_const,nsmul_eq_mul,mul_one] at hq
      unfold Terminal.tagsAt
      omega
  have ha : 4 ∣ ∑ y ∈ ordinary V J W, degree (ends D L T p c) S y := by
    rw [ordinary,sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
    refine dvd_sum fun a _ => ?_
    by_cases hv : Incident (ends D L T p c) S (.inl a)
    · have he : degree (ends D L T p c) S (.inl a) = degree (ends D L T p c) univ (.inl a) := by
        refine sum_subset z.inside fun e he hn => ?_
        have hu (b) : ends D L T p c e b ≠ .inl a :=
          fun hu => hn (z.closed _ hv _ he b hu)
        simp [inc,hu]
      rw [he,at_slot h]
      exact quota_four hc _
    · have he : degree (ends D L T p c) S (.inl a) = 0 := by
        refine sum_eq_zero fun e he => ?_
        have hu (b) : ends D L T p c e b ≠ .inl a := fun hu => hv ⟨e,he,b,hu⟩
        simp [inc,hu]
      rw [he]
      exact dvd_zero _
  obtain ⟨n,hn⟩ := ha
  rw [hh.parity,hn,show 4*n/2 = 2*n by omega,pow_mul]
  norm_num

theorem signed (h : Within D (sheets L) T p c) (hc : 4 ∣ c)
    (hs : ∀ i u, D.node i = some u → u.2 = (D.place i).1.1)
    (hb : ∀ u, ∑ i ∈ atHub D.node u, value (D.side i) = 0)
    (hd : 1 ≤ d) :
    ∃ (name : Inputs D L T p c → Signed (Inputs D L T p c ⊕ Node V J W)), ∃ bit,
      Decision (ends D L T p c) (polarity D L T p c) univ hub free (d^3) name bit := by
  apply decide_permitted (even h hc hs hb) _ _ _ (pow_pos hd _)
  intro S hS
  have hh := mem_components.mp hS
  by_cases hu : ∃ v, Incident (ends D L T p c) S v ∧ free v
  · obtain ⟨v,hv,hf⟩ := hu
    exact ⟨v,hv,fun _ => hf⟩
  · push Not at hu
    obtain ⟨e,he⟩ := hh.nonempty
    exact ⟨_,⟨e,he,true,rfl⟩,fun hn => (hn (component_positive hh hu h hc hb)).elim⟩

end LinearArboricity.Terminal.Project.Level
