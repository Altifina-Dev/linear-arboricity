import LinearArboricity.WaitingAlignment

/-! Fragment choices on raw edges, together with the side bounds
for every simultaneous reversal of the chosen fragments. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs Directions Sequence

attribute [local instance 2500] sigmaEq

universe u

variable {V D : Type u} {E J : Type*} [Fintype V] {g : Ends E V} {c : Ends E Bool}
    {X Y S R F : Finset E} {r b m n k N : ℕ} {u v : V} {e f : E} {s : E → Bool}
    {hub : V → Prop} {a : E → Bool}

abbrev Label (E : Type*) := Bool × Finset E

noncomputable def fee (k m n : ℕ) (w L : ℝ) :=
  ⌈(k:ℝ)*w / m⌉₊ + ⌈(k:ℝ)*L / n⌉₊

noncomputable def loose (g : Ends E V) (S : Finset E) (hub : V → Prop)
    (label : E → Label E) (i : Label E) :=
  (S ×ˢ (univ : Finset Bool)).filter fun d => label d.1 = i ∧ ¬ hub (tail g d)

structure FragmentPlan (g : Ends E V) (c : Ends E Bool) (S R : Finset E) (r : ℕ)
    (hub : V → Prop) (P : V → J) (w : J → ℝ) (k m n : ℕ) (L : ℝ)
    (A : Type*) (π : Continuation V A) (x : V → A) (large : V → Prop) (N : ℕ) where
  label : E → Label E
  sign : E → Bool
  routed : Label E → Finset (Sequence (graph g (ordinary g R r)))
  mem : ∀ e ∈ S, e ∈ (label e).2
  size : ∀ e ∈ S, (label e).2.card ≤ 2*r+6*m+1
  other : ∀ e ∈ S, ((label e).2 \ ordinary g R r).card ≤ 2*r+2+12*n
  count : ∀ i, (routed i).card ≤ 2*(4+30*n)+1
  valid : ∀ i, ∀ q ∈ routed i, Valid large π x N q
  cover : ∀ e ∈ ordinary g R r, ∃ q ∈ routed (label e), q.hit (endpoints g e)
  free : (∀ v, ¬hub v → degree g S v ≤ 1) → ∀ i, (loose g S hub label i).card ≤ 2
  cost : ∀ j, ∀ z : Label E → Bool,
    ∑ v ∈ hubs hub P j, |∑ e ∈ S, contribution g c v e (sign e == z (label e))| ≤
      2*(fee k m n (w j) L:ℤ)

variable (h : ∀ v, hub v → ∑ e ∈ F ∪ R, contribution g c v e (s e) = 0)
    (x : V → (from_signs g c (F ∪ R) s hub h).Choice)

omit [Fintype V] in
lemma zone_inside {i : E} (hi : i ∈ F ∪ R) (T : Finset (Link h)) :
    zone (incidence h x).adj T i ⊆ F ∪ R := by
  intro e he
  rcases mem_insert.mp he with he|he
  · exact he.symm ▸ hi
  · obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp he
    exact port_mem h x j b

omit [Fintype V] in
lemma zone_other (T : Finset (Link h)) (hi : e ∈ F ∪ R)
    (hc : (zone (incidence h x).adj T e ∩ (F ∪ exceptional g R r)).card ≤ 2+12*n) :
    (zone (incidence h x).adj T e \ ordinary g R r).card ≤ 2+12*n := by
  refine le_trans (card_le_card ?_) hc
  intro f hf
  obtain ⟨hf,ho⟩ := mem_sdiff.mp hf
  refine mem_inter.mpr ⟨hf,?_⟩
  rcases mem_union.mp (zone_inside h x hi T hf) with hh|hh
  · exact mem_union_left _ hh
  · exact mem_union_right _ (Classical.byContradiction fun ht => ho (mem_sdiff.mpr ⟨hh,ht⟩))

variable [Fintype E] {L : ℝ} {M : D → Finset (Sym2 V)}

lemma zone_routes (hr : 2 ≤ r) (hr' : 10*b ≤ r)
    (hx : ∀ Q : Sequence (graph g (ordinary g R r)),
      Danger (largeHub g (F ∪ R) hub L) M b N Q →
        ¬ Q.passage (continuation g R hr (from_signs g c (F ∪ R) s hub h)) x)
    (T : Finset (Link h)) (hm : 2 < N)
    (hc : ∀ e, (zone (incidence h x).adj T e).card < N)
    (hd : ∀ e, (piece (incidence h x).adj T e ∩
      restrictedLinks h x L (F ∪ exceptional g R r) a).card ≤ 6*n)
    (he : ∀ e, (zone (incidence h x).adj T e ∩ (F ∪ exceptional g R r)).card ≤ 2+12*n) :
    ∃ B : Finset E → Finset (Sequence (graph g (ordinary g R r))),
      (∀ U, (B U).card ≤ 2*(4+30*n)+1) ∧
      (∀ U, ∀ q ∈ B U, Valid (largeHub g (F ∪ R) hub L)
        (continuation g R hr (from_signs g c (F ∪ R) s hub h)) x N q) ∧
      ∀ e ∈ ordinary g R r, ∃ q ∈ B (zone (incidence h x).adj T e), q.hit (endpoints g e) := by
  let G := graph g (ordinary g R r)
  let W := from_signs g c (F ∪ R) s hub h
  let p := incidence h x
  have hg : Girth G (10*b) := fun v q hq => hr'.trans_lt (girth g R r v q hq)
  have hh (U : Finset E) : ∃ B : Finset (Sequence G), B.card ≤ 2*(4+30*n)+1 ∧
      (∀ q ∈ B, Valid (largeHub g (F ∪ R) hub L) (continuation g R hr W) x N q) ∧
      (∀ e, zone p.adj T e = U → e ∈ ordinary g R r → ∃ q ∈ B, q.hit (endpoints g e)) := by
    by_cases hU : ∃ e, zone p.adj T e = U
    · obtain ⟨e,rfl⟩ := hU
      have hb := p.bad_bound _ _ _ e (hd e) (he e)
      obtain ⟨B,hB,hv,hu⟩ := cover_all hg (pair_proper hr W x) hx
        (aligned h x L hr a T e) hm (hc e) (fun _ => ordinary_edge hr) hb
      refine ⟨B,hB,hv,fun f hf ho => hu _ ?_ ho⟩
      rw [← hf]
      exact mem_insert_self _ _
    · exact ⟨∅,by simp,by simp,fun e he => False.elim (hU ⟨e,he⟩)⟩
  choose B hB hv hu using hh
  exact ⟨B,hB,hv,fun e he => hu _ e rfl he⟩

end LinearArboricity.Terminal.Links
