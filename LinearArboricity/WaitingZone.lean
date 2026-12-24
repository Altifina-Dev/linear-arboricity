import LinearArboricity.WaitingCuts
import LinearArboricity.WaitingLimited

/-! Fragments as components of the uncut links. An element of V
stands for a raw edge, with two distinct ends indexed by Bool. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs

variable {V E : Type*} {g : Ends E V} {A S R F T X Y : Finset E}
    {s : ℕ} {u v w : V} {e f : E}

noncomputable def zone (g : Ends E V) (S : Finset E) (v : V) :=
  insert v (nodes g (piece g S v))

lemma zone_mem : u ∈ zone g S v ↔ joined g S v u := by
  constructor
  · intro hu
    rcases mem_insert.mp hu with rfl|hu
    · exact fun _ _ => Iff.rfl
    obtain ⟨⟨e,b⟩,he,rfl⟩ := mem_image.mp hu
    obtain ⟨he,hj⟩ := mem_filter.mp (mem_product.mp he).1
    exact hj.trans (joined_edge he false b)
  · intro h
    refine (h (zone g S v) ?_).mp (mem_insert_self _ _)
    intro e he b hb
    by_cases h' : g e b = v
    · apply mem_insert_of_mem
      have hh : joined g S v (g e false) := h' ▸ joined_edge (g := g) he b false
      exact node (mem_filter.mpr ⟨he,hh⟩) _
    · apply mem_insert_of_mem
      obtain ⟨⟨f,a⟩,hf,ha⟩ := mem_image.mp ((mem_insert.mp hb).resolve_left h')
      exact node (adjacent_piece (mem_product.mp hf).1 (show g f a = g e b from ha) he) _

lemma joined.zone_eq (h : joined g S v u) : zone g S v = zone g S u := by
  ext w
  rw [zone_mem,zone_mem]
  exact ⟨h.symm.trans,h.trans⟩

lemma zone_bound (g : Ends E V) (S : Finset E) (v : V) :
    (zone g S v).card ≤ (piece g S v).card+1 := by
  have hc := piece_connected g S v
  obtain ⟨X,hx,_,hh,he⟩ := grow (s := (piece g S v).card) hc (piece g S v) (by simp)
  rw [inter_eq_left.mpr hx] at hh
  have heq := eq_of_subset_of_card_le hx hh.ge
  subst X
  exact he

structure Incidence (E V : Type*) where
  useEnd : Dart E → Dart V
  unique : Function.Injective useEnd

namespace Incidence

variable (p : Incidence E V)

def adj : Ends E V := fun e b => (p.useEnd (e,b)).1

lemma degree_two (S : Finset E) (v : V) : degree p.adj S v ≤ 2 := by
  rw [← count_ends]
  refine le_trans (card_le_card_of_injOn (fun a => (p.useEnd a).2) (t := univ)
    (fun _ _ => mem_univ _) ?_) (by simp)
  intro a ha b hb he
  exact p.unique (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he)

noncomputable def used (S : Finset E) :=
  (S ×ˢ (univ : Finset Bool)).image p.useEnd

noncomputable def ends (S : Finset E) (v : V) :=
  zone p.adj S v ×ˢ (univ : Finset Bool)

lemma used_card (S : Finset E) : (p.used S).card = S.card * 2 := by
  rw [used,card_image_of_injective _ p.unique,card_product,card_univ,Fintype.card_bool]

lemma used_ends (S : Finset E) (v : V) :
    p.used (piece p.adj S v) ⊆ p.ends S v := by
  intro d hd
  obtain ⟨⟨e,b⟩,he,rfl⟩ := mem_image.mp hd
  exact mem_product.mpr ⟨mem_insert_of_mem (node (mem_product.mp he).1 b),mem_univ _⟩

lemma free_ends (S : Finset E) (v : V) :
    (p.ends S v \ p.used (piece p.adj S v)).card ≤ 2 := by
  rw [card_sdiff_of_subset (p.used_ends S v),p.used_card,ends,card_product,
    card_univ,Fintype.card_bool]
  have := zone_bound p.adj S v
  omega

lemma restricted (S A : Finset E) (v : V) (X : Finset V) (a : V → Bool)
    (hr : ∀ i ∈ S, ∀ b, charged X a (p.useEnd (i,b)) → i ∈ A) :
    (zone p.adj S v ∩ X).card ≤ 2 + (piece p.adj S v ∩ A).card * 2 := by
  let Q := piece p.adj S v
  let B := p.ends S v \ p.used Q
  have hsub : (zone p.adj S v ∩ X).image (fun u => (u,a u)) ⊆ B ∪ p.used (Q ∩ A) := by
    intro d hd
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
    obtain ⟨hu,hx⟩ := mem_inter.mp hu
    by_cases h : (u,a u) ∈ p.used Q
    · obtain ⟨⟨i,b⟩,hi,he⟩ := mem_image.mp h
      have hi := (mem_product.mp hi).1
      have ha := hr i (mem_filter.mp hi).1 b (by rw [he]; exact ⟨hx,rfl⟩)
      exact mem_union_right _ (mem_image.mpr ⟨(i,b),mem_product.mpr
        ⟨mem_inter.mpr ⟨hi,ha⟩,mem_univ _⟩,he⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_product.mpr ⟨hu,mem_univ _⟩,h⟩)
  have he := card_le_card hsub
  rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)] at he
  exact he.trans ((card_union_le _ _).trans (Nat.add_le_add (p.free_ends S v) (p.used_card _).le))

end Incidence
end LinearArboricity.Terminal.Links
