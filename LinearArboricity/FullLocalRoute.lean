import LinearArboricity.WaitingZoneCover

/-! Dividing a fragment into edge-disjoint paths. The paths belong
to the fragment and cover exactly its ordinary raw edges. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs Directions Sequence

variable {V E I A J : Type*} [Fintype E] {G : SimpleGraph V} {g : Ends I E}
    {π : Continuation V A} {x : V → A} {m h s : ℕ} {e : E}
    {T U : Finset I} {K X : Finset E} {edge : E → Sym2 V}
    {large : V → Prop} {R : J → Finset (Sym2 V)}

def PathPieces (G : SimpleGraph V) (X : Finset E) (edge : E → Sym2 V)
    (π : Continuation V A) (x : V → A) (large : V → Prop) (m s : ℕ) :=
  ∃ D : Finset (Finset E), D.card ≤ s ∧ D.biUnion id = X ∧
    (D : Set (Finset E)).PairwiseDisjoint id ∧
    ∀ B ∈ D, ∃ P : Sequence G, Valid large π x m P ∧
      (∀ i j, i ≤ P.len → j ≤ P.len → P.atV i = P.atV j → i = j) ∧
      ∀ a, P.hit a ↔ a ∈ B.image edge

private theorem path_zone (hg : Girth G (10*h)) (hπ : ∀ u v, ¬π.link v (x v) u u)
    (hx : ∀ Q : Sequence G, Danger large R h m Q → ¬ Q.passage π x)
    (hal : Aligned G g T edge π x large)
    (hm : 2 < m) (hk : (zone g T e).card < m) (he : edge e ∈ G.edgeSet) :
    ∃ P : Sequence G, Valid large π x m P ∧
      (∀ i j, i ≤ P.len → j ≤ P.len → P.atV i = P.atV j → i = j) ∧
      ∀ a, P.hit a ↔ a ∈ (zone g T e).image edge := by
  let B := (zone g T e).image edge
  let rule := through π large B
  have hn := no_circuit hg hπ hx B
  have hb (P : Sequence G) (hp : P.len = m) (hP : P.passage rule x) : False :=
    (not_lt.mpr (through_length hP (by omega))) (by
      rw [hp]
      exact card_image_le.trans_lt hk)
  obtain ⟨P,hP⟩ := longest rule x (by omega : 0 < m) he
  have aligned' : Aligned G g (piece g T e) edge π x large :=
    fun i hi ↦ hal i (mem_filter.mp hi).1
  have inside (i) (hi : i ∈ piece g T e) (b) : g i b ∈ zone g T e :=
    mem_insert_of_mem (node hi b)
  have covers (f) (hf : f ∈ zone g T e) : P.hit (edge f) := by
    refine pass_zone aligned' inside hP.meets
      (stable_hit hP.fits (hP.terminal hn hb) (hP.reverse.terminal hn hb)) f ?_
    apply zone_mem.mpr
    intro W hw
    have hh := piece_connected g T e
    by_cases hel : e ∈ W
    · exact iff_of_true hel (insert_subset hel (all_nodes hh hel hw) hf)
    · have hnot : stable g (piece g T e) (univ \ W) := by
        intro i hi b h
        refine mem_sdiff.mpr ⟨mem_univ _,fun hn ↦ (mem_sdiff.mp h).2 ?_⟩
        simpa using hw i hi (!b) hn
      have ha : e ∈ univ \ W := mem_sdiff.mpr ⟨mem_univ _,hel⟩
      exact iff_of_false hel (mem_sdiff.mp (insert_subset ha (all_nodes hh ha hnot) hf)).2
  obtain ⟨k,hk',hk''⟩ := hP.meets
  have hne := hn _ hP.fits (by omega) hP.short
  refine ⟨P,⟨hP.short,fun i hi hi' ↦ (hP.fits i hi hi').1,
    fun i hi hi' ↦ (hP.fits i hi hi').2.1⟩,?_,?_⟩
  · intro i j hi hj he
    by_cases hi' : 0 < i ∧ i < P.len
    · exact P.simple _ _ hi'.1 hi'.2 hj he
    by_cases hj' : 0 < j ∧ j < P.len
    · exact (P.simple _ _ hj'.1 hj'.2 hi he.symm).symm
    rcases (show i = 0 ∨ i = P.len by omega) with rfl|rfl <;>
      rcases (show j = 0 ∨ j = P.len by omega) with rfl|rfl <;>
        first | rfl | exact (hne he).elim | exact (hne he.symm).elim
  · intro a
    constructor
    · rintro ⟨i,hi,rfl⟩
      by_cases hl : P.len ≤ 1
      · rw [show i = k by omega,hk'']
        exact mem_image_of_mem edge (mem_insert_self _ _)
      by_cases hi' : i = 0
      · subst i
        exact (hP.fits 1 (by omega) (by omega)).2.2.1
      · exact (hP.fits i (by omega) hi).2.2.2
    · rintro ha
      obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
      exact covers _ hf

theorem path_pieces (hg : Girth G (10*h)) (hπ : ∀ u v, ¬π.link v (x v) u u)
    (hx : ∀ Q : Sequence G, Danger large R h m Q → ¬ Q.passage π x)
    (hal : Aligned G g (piece g T e \ U) edge π x large)
    (hm : 2 < m) (hk : (zone g T e).card < m)
    (ho : ∀ f ∈ X, edge f ∈ G.edgeSet)
    (hu : ∀ i ∈ piece g T e \ U, ∀ b, g i b ∈ X)
    (hs : (piece g T e ∩ U).card ≤ s) :
    PathPieces G (zone g T e ∩ X) edge π x large m (2*s+1) := by
  let W := piece g T e \ U
  let Z := zone g W
  let Y := zone g T e ∩ X
  let D := Y.image Z
  have inside (f) (hf : f ∈ Y) : Z f ⊆ Y := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hf
    obtain ⟨⟨i,b⟩,hi,rfl⟩ := mem_image.mp hj
    have ht := (mem_filter.mp (mem_product.mp hi).1).1
    exact mem_inter.mpr ⟨mem_insert_of_mem (node (mem_sdiff.mp ht).1 b),hu i ht b⟩
  refine ⟨D,?_,?_,?_,?_⟩
  · have hh : D ⊆ (seeds g T U e).image Z := by
      intro B hB
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hB
      obtain ⟨z,hz,hf⟩ := mem_biUnion.mp (seeds_cover g T U e (mem_inter.mp hf).1)
      exact mem_image.mpr ⟨z,hz,(zone_mem.mp hf).zone_eq⟩
    exact ((card_le_card hh).trans card_image_le).trans ((seeds_size _ _ _ _).trans (by omega))
  · ext f
    constructor
    · intro hf
      obtain ⟨B,hB,hf⟩ := mem_biUnion.mp hf
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hB
      exact inside z hz hf
    · exact fun hf ↦ mem_biUnion.mpr ⟨Z f,mem_image_of_mem Z hf,mem_insert_self _ _⟩
  · intro B hB C hC hne
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hB
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hC
    exact disjoint_left.mpr fun _ h h' ↦ hne ((zone_mem.mp h).zone_eq.trans
      (zone_mem.mp h').zone_eq.symm)
  · intro B hB
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hB
    exact path_zone hg hπ hx hal hm
      ((card_le_card ((inside _ hf).trans inter_subset_left)).trans_lt hk) (ho f (mem_inter.mp hf).2)

end LinearArboricity.Terminal.Links
