import LinearArboricity.WaitingIndependentLinks

/-! The short return test. Index the edges by their distinct starting
vertices as in the orientation of the small forest. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal
open LocalLemma Sampling Sequence Directions

variable {V A : Type*} [Fintype V] {G : SimpleGraph V} {d h : ℕ}

structure SegmentTest (V : Type*) (h : ℕ) where
  ends : Finset V
  starts : Finset V
  other : V → V
  sub : starts ⊆ ends
  small : ends.card ≤ 2*h
  size : starts.card ≤ h

namespace SegmentTest

variable (T : SegmentTest V h) (G : SimpleGraph V) (π : Continuation V A)

noncomputable def light :=
  T.starts.filter fun v => (directions G T.ends (10*h) v).card ≤ 64

def short (v : V) (a : A) :=
  ∃ w ∈ directions G T.ends (10*h) v, π.link v a (T.other v) w

noncomputable def hits (x : V → A) := T.starts.filter fun v => T.short G π v (x v)

def crowded (x : V → A) := 3*h ≤ 8*(T.hits G π x).card

lemma read (x y : V → A) (he : ∀ v ∈ T.starts, x v = y v) :
    T.crowded G π x ↔ T.crowded G π y := by
  have hh : T.hits G π x = T.hits G π y :=
    filter_congr fun v hv => by rw [he v hv]
  rw [crowded,crowded,hh]

lemma heavy (hg : ∀ x, ∀ p : G.Walk x x, p.IsCycle → 100 * (↑(10*h : ℕ) : ℝ) * Real.log d < p.length)
    (hs : 2*h ≤ d^3) (hh : 1 ≤ h) (hd : 1 ≤ Real.log d) :
    8 * (T.starts \ T.light G).card ≤ h := by
  let B := T.starts \ T.light G
  have hB : B ⊆ T.ends := fun _ hv => T.sub (mem_sdiff.mp hv).1
  have hb (v) (hv : v ∈ B) : 64 ≤ (directions G T.ends (10*h) v).card :=
    le_of_not_gt fun h' => (mem_sdiff.mp hv).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,h'.le⟩)
  have he := (sum_le_sum hb).trans ((sum_le_sum_of_subset hB).trans
    (directions_bound (s := 10*h) hg (T.small.trans hs) (by omega) hd))
  rw [sum_const,smul_eq_mul] at he
  have := T.small
  change 8 * B.card ≤ h
  omega

lemma many (x : V → A) (hx : T.crowded G π x)
    (hh : 8 * (T.starts \ T.light G).card ≤ h) :
    (h+3)/4 ≤ ((T.light G).filter fun v => T.short G π v (x v)).card := by
  have hs : T.hits G π x ⊆
      (T.starts \ T.light G) ∪ ((T.light G).filter fun v => T.short G π v (x v)) := by
    intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    by_cases h : v ∈ T.light G
    · exact mem_union_right _ (mem_filter.mpr ⟨h,he⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hv,h⟩)
  have := (card_le_card hs).trans (card_union_le _ _)
  unfold crowded at hx
  omega

variable [Fintype A] {p : V → A → ℝ} {δ : ℝ}

lemma bound (hp : ∀ v a, 0 ≤ p v a) (ht : ∀ v, ∑ a, p v a = 1)
    (hδ : 0 ≤ δ) (hδ' : 64*δ ≤ 1) (hr : ∀ v ∈ T.starts, rare π p δ v)
    (hh : 8 * (T.starts \ T.light G).card ≤ h) :
    mean (weight p) (event (T.crowded G π)) ≤ 2^h * (64*δ)^((h+3)/4) := by
  refine union_bound hp ht (by positivity) hδ'
    ((card_filter_le _ _).trans T.size) (T.short G π) ?_
    (T.crowded G π) (fun x hx => T.many G π x hx hh)
  intro v hv
  obtain ⟨hv,he⟩ := mem_filter.mp hv
  let W := directions G T.ends (10*h) v
  let P := fun w a => π.link v a (T.other v) w
  refine (union_events (hp v) W P (T.short G π v) (fun _ h => h)).trans ?_
  have hb (w) (_ : w ∈ W) : mean (p v) (event (P w)) ≤ δ := hr v hv _ _
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) hδ

end SegmentTest
end LinearArboricity.Terminal
