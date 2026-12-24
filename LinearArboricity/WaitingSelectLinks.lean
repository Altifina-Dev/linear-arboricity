import LinearArboricity.WaitingStarts

/-! Simultaneous link choice for ordinary edges, with segment
budgets obtained from the maximum lengths of the real passages. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Sequence Directions Trace Signs

universe u

variable {V W : Type u} {E : Type*} [Fintype W] [Fintype V] {G : SimpleGraph W}
    {d b M r l N D k m n : ℕ} {g : Ends E V} {c : Ends E Bool}
    {R S F : Finset E} {s : E → Bool} {hub : V → Prop} {L : ℝ} {raw : Sym2 W → E}

def Budget (d b M r N D : ℕ) (L : ℝ) :=
  let Z := M*2*b*4^b
  let δ := 2/L
  2 ≤ r ∧ 10*b ≤ r ∧ 2*b ≤ d^3 ∧ 1 ≤ b ∧ b ≤ N ∧
  1 ≤ Real.log d ∧ 100 * (↑(10*b : ℕ) : ℝ) * Real.log d ≤ r ∧
  2 ≤ L ∧ 64*δ ≤ 1 ∧
  (1+(N:ℝ)) *
    (2*(N*((N+1)*(D:ℝ)))*↑(Z*(2*b)+1 : ℕ)*δ^(2*b) +
      (↑(D*Z:ℕ)+1:ℝ)*(2^b*(64*δ)^((b+3)/4))) ≤ 1/4

variable (h : ∀ v, hub v → ∑ e ∈ F ∪ R, contribution g c v e (s e) = 0)

theorem select (hd : ∀ v, G.degree v ≤ 4) (route : Routes G raw M)
    (hu : ∀ v, degree g (F ∪ R) v ≤ D) (hb : Budget d b M r N D L) :
    let π := continuation g R hb.1 (from_signs g c (F ∪ R) s hub h)
    let large := largeHub g (F ∪ R) hub L
    let Z := steps (G := G) (b := b) g R r raw
    ∃ (x : V → (from_signs g c (F ∪ R) s hub h).Choice)
      (T : Segment G b → SegmentTest V b) (a : Segment G b → Sym2 V → V),
      (∀ i, Oriented large (Z i) (T i) (a i)) ∧
      (∀ i, ¬ (T i).crowded (graph g (ordinary g R r)) π x) ∧
      (∀ Q : Sequence (graph g (ordinary g R r)), Danger large Z b N Q → ¬ Q.passage π x) := by
  let W' := from_signs g c (F ∪ R) s hub h
  let large := largeHub g (F ∪ R) hub L
  let Z := steps (G := G) (b := b) g R r raw
  let H := graph g (ordinary g R r)
  obtain ⟨hr,hr',hd',hb,hb',hz,hz',hl,hl',cost⟩ := hb
  have hg : Girth H b := fun v q hq => lt_of_le_of_lt (by omega) (girth g R r v q hq)
  have hg' (v) (q : H.Walk v v) (hq : q.IsCycle) :
      100 * (↑(10*b : ℕ) : ℝ) * Real.log d < q.length :=
    lt_of_le_of_lt hz' (Nat.cast_lt.mpr (girth g R r v q hq))
  have hl : 0 < L := lt_of_lt_of_le (by norm_num) hl
  have hh (v) : H.degree v ≤ D :=
    (degree_bound (sdiff_subset.trans subset_union_right) v).trans (hu v)
  have hs : ∀ i, ∀ e ∈ Z i, e ∈ H.edgeSet := steps_edge hr
  choose T a ho ht using fun i => exact_starts hg (hs i) (steps_size i) large
  have hf : ∀ e, (univ.filter fun i => e ∈ Z i).card ≤ M*2*b*4^b :=
    steps_count hr hd route
  have he (v) : ((univ.filter fun i => v ∈ (T i).starts).card : ℝ) ≤
      (↑(D*(M*2*b*4^b):ℕ)+1:ℝ) :=
    (Nat.cast_le.mpr (starts_bound hs ht hh hf v)).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨x,_,hc,hx,_⟩ := choose_links (rule := continuation g R hr W') W'.law_pos
    W'.law_sum (by positivity : 0 ≤ 2/L) hl' (fun _ hv => marginal R hr hub h hv.1 hl hv.2)
    hg' hd' hb hz hb' hh ho hf he (le_add_of_nonneg_left (Nat.cast_nonneg _)) cost
  exact ⟨x,T,a,ho,hc,hx⟩

end LinearArboricity.Terminal.Links
