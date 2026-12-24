import LinearArboricity.PaymentComplete

/-! Pair ports along actual paths after the first joins, including
the length-zero path. Only singly occupied paths use temporary pairs. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting Cycles Cycles.StageRanks Cut Cut.Draw Cut.Join

universe u

variable {V : Type u} [Fintype V] {k : ℕ}

namespace Ports

variable {U : Type u} [Fintype U] {G : SimpleGraph V} {s : U → V} {p : U → U}

noncomputable def count (s : U → V) (v : V) := (univ.filter fun x => s x = v).card

def Room (G : SimpleGraph V) (s : U → V) := ∀ v, G.degree v + count s v ≤ 2

def along (G : SimpleGraph V) (s : U → V) : SimpleGraph U where
  Adj x y := x ≠ y ∧ G.Reachable (s x) (s y)
  symm _ _ h := ⟨h.1.symm,h.2.symm⟩
  loopless _ h := h.1 rfl

structure PathPairs (G : SimpleGraph V) (s : U → V) (p : U → U) : Prop extends Pairing p where
  follow : ∀ x y, (along G s).Adj x y → p x = y

noncomputable def part (G : SimpleGraph V) (s : U → V) (c : G.ConnectedComponent) :=
  univ.filter fun x => s x ∈ c.supp

lemma part_card (c : G.ConnectedComponent) :
    (part G s c).card = ∑ v : ↥c, count s v := by
  have he := sum_card_fiberwise_eq_card_filter univ c.supp.toFinset s
  rw [sum_subtype _ (fun v => Set.mem_toFinset (s := c.supp) (a := v))] at he
  simpa only [Set.mem_toFinset] using he.symm

lemma Room.degree (h : Room G s) (v : V) : G.degree v ≤ 2 :=
  (Nat.le_add_right _ _).trans (h v)

lemma Room.two (h : Room G s) (c : G.ConnectedComponent) : (part G s c).card ≤ 2 := by
  have hc : ∑ v : ↥c, count s v ≤ ∑ v : ↥c, (2 - G.degree v) :=
    sum_le_sum fun v _ => by have := h v; omega
  rw [part_card]
  rcases Ends.deficit G h.degree c with he | he <;> omega

lemma Room.unique (h : Room G s) (x y z : U) (hy : (along G s).Adj x y)
    (hz : (along G s).Adj x z) : y = z := by
  let c := G.connectedComponentMk (s x)
  have hx : x ∈ part G s c := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hh : ((part G s c).erase x).card ≤ 1 := by
    rw [card_erase_of_mem hx]
    have := h.two c
    omega
  exact card_le_one.mp hh y (mem_erase.mpr ⟨hy.1.symm,
    mem_filter.mpr ⟨mem_univ _, ConnectedComponent.sound hy.2.symm⟩⟩) z
    (mem_erase.mpr ⟨hz.1.symm,mem_filter.mpr ⟨mem_univ _, ConnectedComponent.sound hz.2.symm⟩⟩)

lemma Room.pair (h : Room G s) {I : Type*} {l : U → I} {b : U → Bool}
    (hb : BalancedPorts l b) : ∃ p, PathPairs G s p := by
  obtain ⟨q,hq⟩ := Cut.Join.initial hb
  obtain ⟨p,hp,hf⟩ := extend h.unique hq.toPairing
  exact ⟨p,hp,hf⟩

lemma Room.partner (h : Room G s) (hp : PathPairs G s p) (x : U)
    (hs : ∀ v, G.Reachable (s x) v → G.degree v + count s v = 2) :
    G.Reachable (s x) (s (p x)) := by
  let c := G.connectedComponentMk (s x)
  have hx : x ∈ part G s c := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hh : (part G s c).card = 2 := by
    have hc : ∑ v : ↥c, count s v = ∑ v : ↥c, (2 - G.degree v) := by
      refine sum_congr rfl fun v _ => ?_
      have := hs v (c.reachable_of_mem_supp (show s x ∈ c.supp from rfl) v.property)
      omega
    have he := Ends.deficit G h.degree c
    rw [← hc,← part_card] at he
    exact he.resolve_left (card_pos.mpr ⟨_,hx⟩).ne'
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((part G s c).erase x).card by
    rw [card_erase_of_mem hx,hh]; decide)
  have hr := c.reachable_of_mem_supp (show s x ∈ c.supp from rfl)
    (mem_filter.mp (mem_of_mem_erase hy)).2
  rw [hp.follow x y ⟨(mem_erase.mp hy).1.symm,hr⟩]
  exact hr

end Ports
end LinearArboricity.Payment
