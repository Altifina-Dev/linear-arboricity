import LinearArboricity.Signals

/-! A common sign experiment for all walks of a level. The same
independent coordinates give the global and local influence bounds
and the fee at each hub. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open Signs

universe u v w

variable {E : Type u} {V : Type v} {J : Type w} [Fintype J]
    {L : List (List (Signed E))} {S : Finset E} {C : Finset (Signed E)}
    {g : Ends E V} {c : Ends E Bool}
    {m : ℕ} {hub : V → Option J} {name : E → Signed E} {bit : E → Bool}

structure Signals (g : Ends E V) (c : Ends E Bool) (S : Finset E)
    (hub : V → Option J) (m : ℕ) (L : List (List (Signed E)))
    (C : Finset (Signed E)) (name : E → Signed E) (bit : E → Bool) : Prop where
  pieces : Pieces g c S L
  cuts : Cuts (fun a : Signed E => hub (tail g a.1)) m L.flatten C
  names : Assignment L C S name bit

theorem signal_choice (hp : Pieces g c S L) (hub : V → Option J) (hm : 0 < m) :
    ∃ C name bit, Signals g c S hub m L C name bit := by
  obtain ⟨C,hC⟩ := mark_list (fun a : Signed E => hub (tail g a.1))
    (show L.flatten.Nodup from List.Nodup.of_map _ hp.nodup) hm
  obtain ⟨name,bit,hh⟩ := assignment hp.covers C
  exact ⟨C,name,bit,hp,hC,hh⟩

omit [Fintype J] in
theorem Signals.random (h : Signals g c S hub m L C name bit) (x : Signed E → Bool) :
    ∀ v, |∑ e ∈ S, contribution g c v e (x (name e) == bit e)| ≤
      2 * charges g v (Fragments.cuts C x) L.flatten := by
  obtain ⟨b,hb,hs⟩ := h.pieces.cut (Fragments.cuts C x) (initial x)
  intro v
  apply le_trans _ (hs v)
  apply le_of_eq
  congr 1
  exact sum_congr rfl fun e he => by rw [h.names.read x hb e he]

omit [Fintype J] in
theorem Signals.exact (h : Signals g c S hub m L C name bit) (x : Signed E → Bool)
    (v : V) (hv : hub v = none) :
    ∑ e ∈ S, contribution g c v e (x (name e) == bit e) = 0 := by
  have hh := h.random x v
  rw [inactive h.cuts v hv,mul_zero,abs_nonpos_iff] at hh
  exact hh

omit [Fintype J] in
theorem Signals.group (h : Signals g c S hub m L C name bit) (x : Signed E → Bool)
    (j : J) (T : Finset E) (ht : ∀ e ∈ S, ∀ b, hub (g e b) = some j → e ∈ T)
    (U : Finset V) (hu : ∀ v ∈ U, hub v = some j) :
    ∑ v ∈ U, |∑ e ∈ S, contribution g c v e (x (name e) == bit e)| ≤
      2 * (⌈(T.card : ℝ) / m⌉₊ : ℤ) := by
  have hh := sum_le_sum (s := U) (fun v _ => h.random x v)
  rw [← mul_sum] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (charges_sum h.cuts h.pieces j T ht U hu x)
    (by decide))

omit [Fintype J] in
theorem Signals.few (h : Signals g c S hub m L C name bit) (i : Signed E)
    (T : Finset E) (ht : T ⊆ S) (U : Finset V)
    (hu : ∀ e ∈ T, ∃ d, g e d ∈ U) :
    (T.filter fun e => name e = i).card ≤ 4 * U.card := by
  let R (v : V) := T.filter fun e => ∃ d, g e d = v
  let Q (v : V) := (R v).filter fun e => name e = i
  have hh (v : V) : (Q v).card ≤ 4 :=
    h.names.node h.pieces i (R v) ((filter_subset _ _).trans ht) v
      (fun _ ha => (mem_filter.mp ha).2)
  have he : T.filter (fun e => name e = i) ⊆ U.biUnion Q := by
    intro e he
    obtain ⟨he,hj⟩ := mem_filter.mp he
    obtain ⟨d,hd⟩ := hu e he
    exact mem_biUnion.mpr ⟨_,hd,mem_filter.mpr ⟨mem_filter.mpr ⟨he,d,rfl⟩,hj⟩⟩
  apply le_trans ((card_le_card he).trans card_biUnion_le)
  exact (sum_le_sum (fun v _ => hh v)).trans_eq (by rw [sum_const,smul_eq_mul,mul_comm])

omit [Fintype J] in
theorem Signals.all (h : Signals g c S hub m L C name bit) (i : Signed E)
    (T : Finset E) (ht : T ⊆ S) (hv : ∀ e ∈ T, ∃ d, (hub (g e d)).isSome) :
    (T.filter fun e => name e = i).card ≤ 8*m :=
  h.names.total h.pieces h.cuts.gap i T ht hv

end LinearArboricity.Fragments
