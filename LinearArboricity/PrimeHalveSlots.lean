import LinearArboricity.PrimeHalveEdges
import LinearArboricity.PrimeSlack

/-! Exact halving at an ordinary slot gives an upper bound on
each child's occupied positions after the vacancies are ignored. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.Project.Level
open Signs Splitting Links Fragments

universe u

variable {V I J W : Type u} [Fintype V] [Fintype I] [Fintype W] [Fintype J]
    {D : Input (W × V) I (J × W)} {L : W → SimpleGraph V} {T : Finset (W × V)} {p : W × V → W × V → Bool}
    {c k d : ℕ}

omit [Fintype J] in
lemma count_tags (z : Inputs D L T p c → Bool) (a : (W × V) × Bool) (b : Bool) :
    ((D.used T a).filter (fun i => (z ∘ label D L T p c) i = b)).card =
      ∑ i : I, if z (.inr (.inl i)) = b then
        inc (ends D L T p c) (.inr (.inl i)) (.inl a) else 0 := by
  rw [card_filter,Input.used,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hv : site T (D.place i) = a <;> simp [hv,inc,ends,label]

omit [Fintype J] in
lemma polarity_pos (z : Inputs D L T p c → Bool) (a : (W × V) × Bool)
    (e : Inputs D L T p c) :
    contribution (ends D L T p c) (fun _ _ => true) (.inl a) e (z e) =
      contribution (ends D L T p c) (polarity D L T p c) (.inl a) e (z e) := by
  rcases e with e|i|u <;> simp [contribution,ends,polarity]

omit [Fintype J] in
lemma halves (h : Within D (sheets L) T p c) (hc : 4 ∣ c)
    (z : Inputs D L T p c → Bool) (a : (W × V) × Bool)
    (hz : ∑ e, contribution (ends D L T p c) (polarity D L T p c) (.inl a) e (z e) = 0)
    (b : Bool) :
    ∑ e, (if z e = b then inc (ends D L T p c) e (.inl a) else 0) = quota T (c/2) a := by
  apply Payment.Prime.Slack.half
  · rw [at_slot h,quota_half (by omega : 2 ∣ c)]
  · exact (sum_congr rfl fun e _ => polarity_pos z a e).trans hz

omit [Fintype J] in
lemma bounded (z : Inputs D L T p c → Bool) (a : (W × V) × Bool) (b : Bool)
    (hs : ∑ e, (if z e = b then inc (ends D L T p c) e (.inl a) else 0) = quota T (c/2) a) :
    (usedAt (sheets (fun i => child z i b)) T p a).card +
      ((D.used T a).filter (fun i => (z ∘ label D L T p c) i = b)).card ≤ quota T (c/2) a := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at hs
  rw [count_tags,← hs]
  apply Nat.add_le_add (count_real z a b)
  exact Nat.le_add_right _ _

variable {R : Type u} {name : Inputs D L T p c → R} {bit : Inputs D L T p c → Bool}
    (δ : Decision (ends D L T p c) (polarity D L T p c) univ hub free (d^3) name bit)

include δ in
omit [Fintype J] in
theorem capacity (h : Within D (sheets L) T p c) (hc : 4 ∣ c)
    (x : R → Bool) (b : Bool) (a : (W × V) × Bool) :
    let z := readBit name bit x
    (usedAt (sheets (fun i => child z i b)) T p a).card +
      ((D.used T a).filter (fun i => (z ∘ label D L T p c) i = b)).card ≤ quota T (c/2) a := by
  let z := readBit name bit x
  have ht := δ.exact x (.inl a) rfl (by simp [free,hub])
  exact bounded z a b (halves h hc z a ht b)

end LinearArboricity.Terminal.Project.Level
