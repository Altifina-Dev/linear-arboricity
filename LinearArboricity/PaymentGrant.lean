import LinearArboricity.PaymentReport
import LinearArboricity.PaymentChange

/-! The four list certificates in §12.2, stated directly for
subgraphs of the enumerated cycles. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment

open Body Scale Waiting Splitting Cycles Cycles.StageRanks Terminal.Sequence

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {n q : ℕ}
    {X Z : Finset V} {H G : SimpleGraph V} {C L : Fin n → SimpleGraph V}
    {k : Fin n → Kind} {t : Fin n → b.Time}
    {B : b.Time → Edges V} {T : b.Time → Tickets V}
    {F : Fin q → SimpleGraph V} {r : Fin q}

structure Grant (b : Setup V) (Z : Finset V) (H : SimpleGraph V) (B : b.Time → Edges V)
    (T : b.Time → Tickets V) (C L : SimpleGraph V) (k : Kind) (t : b.Time) : Prop where
  sub : L ≤ C
  stage : k ≠ .rest → Offer b Z (B t) (T t) C.edgeFinset L.edgeFinset k
  rest : k = .rest → L ≤ H ∧
    ((2*b.n+1:ℕ):ℝ)*log (2*b.n+1:ℕ)^10 ≤ L.edgeFinset.card ∧
    (L.edgeFinset.card:ℝ)/100 ≤ (survives L.edgeFinset Z).card

lemma from_offer {C : SimpleGraph V} {E : Edges V} {j : Kind} {i : b.Time}
    (h : Offer b Z (B i) (T i) C.edgeFinset E j) :
    ∃ L, Grant b Z H B T C L j i := by
  obtain ⟨L,he⟩ : ∃ L : SimpleGraph V, L.edgeFinset = E := by
    have hu (L : SimpleGraph V) (hh : L.edgeSet = E) : L.edgeFinset = E := by
      ext e
      rw [mem_edgeFinset,hh]
      rfl
    refine ⟨_,hu (fromEdgeSet (E : Set (Sym2 V))) ?_⟩
    ext e
    rw [edgeSet_fromEdgeSet]
    exact ⟨fun h => h.1,fun hv => ⟨hv,C.not_isDiag_of_mem_edgeSet
      (mem_edgeFinset.mp (h.sub hv))⟩⟩
  refine ⟨L,?_,fun _ => by rw [he]; exact h,fun hh => (h.stage hh).elim⟩
  intro u v ha
  have hh : s(u,v) ∈ L.edgeFinset := mem_edgeFinset.mpr ha
  rw [he] at hh
  exact mem_edgeFinset.mp (h.sub hh)

lemma from_quality {C : SimpleGraph V} {v : V} {p : G.Walk v v}
    (h : Prime.Quality (Prime.size b) Z G) (hg : G ≤ H)
    (hc : p.IsCycle) (he : C.edgeFinset = p.edges.toFinset) :
    Grant b Z H B T C C .rest b.last := by
  have hh := h.2 v p hc
  refine ⟨le_rfl,fun hn => (hn rfl).elim,fun _ => ⟨?_,?_,?_⟩⟩
  · intro u y ha
    have hu : s(u,y) ∈ C.edgeFinset := mem_edgeFinset.mpr ha
    rw [he] at hu
    exact hg (p.edges_subset_edgeSet (List.mem_toFinset.mp hu))
  · rw [he]
    have hu : ((2*b.n+1:ℕ):ℝ) ≤ Prime.size b :=
      Nat.cast_le.mpr (by unfold Prime.size; omega)
    have hl : 1 ≤ ((2*b.n+1:ℕ):ℝ) := by
      exact_mod_cast (show 1 ≤ 2*b.n+1 by omega)
    exact le_trans (mul_le_mul hu (pow_le_pow_left₀ (Real.log_nonneg hl)
      (Real.log_le_log (zero_lt_one.trans_le hl) hu) _) (by positivity)
      (Nat.cast_nonneg _)) hh.1
  · rw [he]
    exact hh.2

lemma grant_lengths (h : ∀ j, Grant b Z H B T (C j) (L j) (k j) (t j)) :
    Lengths L k Z b.d b.θ (tau b.d) (L2 b.d) ((2*b.n+1:ℕ):ℝ) := by
  constructor
  · intro i hi
    have he := (mem_filter.mp hi).2
    exact (((h i).stage (by rw [he]; decide)).pool he).2.1
  · intro i hi
    have he := (mem_filter.mp hi).2
    exact (((h i).stage (by rw [he]; decide)).patch he).1
  · intro i hi
    have he := (mem_filter.mp hi).2
    exact ((h i).stage (by rw [he]; decide)).cycle he
  · intro i hi
    exact ((h i).rest (mem_filter.mp hi).2).2.1
  · intro i hi
    have he := (mem_filter.mp hi).2
    rw [clean,Clean.keep_eq]
    exact (((h i).stage (by rw [he]; decide)).pool he).2.2
  · intro i hi
    rw [clean,Clean.keep_eq]
    by_cases hr : k i = .rest
    · exact ((h i).rest hr).2.2
    · exact ((h i).stage hr).safe hi

end LinearArboricity.Payment
