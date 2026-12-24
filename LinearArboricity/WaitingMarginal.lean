import LinearArboricity.WaitingContinuation

/-! Marginal bound at every large hub, and coverage of its ends. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs Sampling LocalLemma Sequence

variable {V E : Type*} {g : Ends E V} {c : Ends E Bool}
    {S R : Finset E} {r : ℕ} {u v w : V} {s : E → Bool}

lemma covered (hub : V → Prop) (h : ∀ v, hub v → ∑ e ∈ S, contribution g c v e (s e) = 0)
    (hv : hub v) (x : (from_signs g c S s hub h).Choice)
    (a : Dart E) (ha : a ∈ endsAt g S v) :
    ∃ b ∈ endsAt g S v, (from_signs g c S s hub h).pair v x a b ∧
      (positive c s a ↔ ¬positive c s b) := by
  let W := from_signs g c S s hub h
  have he : W.left v = (endsAt g S v).filter (positive c s) := by
    simp [W,from_signs,hv]
  have he' : W.right v = (endsAt g S v).filter (fun a => ¬positive c s a) := by
    simp [W,from_signs,hv]
  by_cases hp : positive c s a
  · have hl : a ∈ W.left v := by rw [he]; exact mem_filter.mpr ⟨ha,hp⟩
    obtain ⟨b,hb,hh⟩ := Twins.positive_exists hl x
    rw [he'] at hb
    exact ⟨b,(mem_filter.mp hb).1,hh,iff_of_true hp (mem_filter.mp hb).2⟩
  · have hl : a ∈ W.right v := by rw [he']; exact mem_filter.mpr ⟨ha,hp⟩
    obtain ⟨b,hb,hh⟩ := Twins.negative_exists hl x
    rw [he] at hb
    exact ⟨b,(mem_filter.mp hb).1,hh,iff_of_false hp (not_not.mpr (mem_filter.mp hb).2)⟩

lemma marginal [Fintype V] (R : Finset E) (hr : 2 ≤ r)
    (hub : V → Prop) (h : ∀ v, hub v → ∑ e ∈ S, contribution g c v e (s e) = 0)
    (hv : hub v) {L : ℝ} (hl : 0 < L) (hd : L ≤ degree g S v) :
    rare (continuation g R hr (from_signs g c S s hub h))
      (from_signs g c S s hub h).law (2/L) v := by
  apply rare_large
  have hu : L ≤ 2*((from_signs g c S s hub h).left v).card := by
    exact hd.trans (by exact_mod_cast (count_left hub h hv).ge)
  rw [inv_le_iff_one_le_mul₀ (by linarith only [hu,hl]),div_mul_eq_mul_div,one_le_div hl]
  linarith only [hu]

end LinearArboricity.Terminal.Links
