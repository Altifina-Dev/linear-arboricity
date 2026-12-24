import LinearArboricity.WaitingCutCosts

/-! Discard the restricted links and those touching an exceptional
edge. Only a bounded number of connected sets of links remain. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs

variable {V E : Type*} {g : Ends E V} {A S R F T X Y : Finset E}
    {s : ℕ} {u v w : V} {e f : E}

noncomputable def seeds (g : Ends E V) (S A : Finset E) (v : V) :=
  insert v (nodes g (piece g S v ∩ A))

lemma seeds_size (g : Ends E V) (S A : Finset E) (v : V) :
    (seeds g S A v).card ≤ (piece g S v ∩ A).card * 2 + 1 := by
  refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ?_) _)
  rw [card_product,card_univ,Fintype.card_bool]

lemma seeds_cover (g : Ends E V) (S A : Finset E) (v : V) :
    zone g S v ⊆ (seeds g S A v).biUnion (zone g (piece g S v \ A)) := by
  let Q := piece g S v
  let U := (seeds g S A v).biUnion (zone g (Q \ A))
  have hv : v ∈ U :=
    mem_biUnion.mpr ⟨v,mem_insert_self _ _,mem_insert_self _ _⟩
  have hh : stable g Q U := by
    intro e he b hb
    by_cases ha : e ∈ A
    · exact mem_biUnion.mpr ⟨_,mem_insert_of_mem (node (mem_inter.mpr ⟨he,ha⟩) _),
        mem_insert_self _ _⟩
    obtain ⟨w,hw,hb⟩ := mem_biUnion.mp hb
    exact mem_biUnion.mpr ⟨w,hw,zone_mem.mpr
      ((zone_mem.mp hb).trans (joined_edge (mem_sdiff.mpr ⟨he,ha⟩) _ _))⟩
  exact insert_subset hv (all_nodes (piece_connected g S v) hv hh)

namespace Incidence

variable (p : Incidence E V)

noncomputable def incident (X : Finset V) (T : Finset E) :=
  T.filter fun e => ∃ b, p.adj e b ∈ X

lemma incident_bound (X : Finset V) (S : Finset E) (v : V) :
    (p.incident X (piece p.adj S v)).card ≤ (zone p.adj S v ∩ X).card * 2 := by
  let Q := piece p.adj S v
  let U := zone p.adj S v ∩ X
  have hl : p.incident X Q ⊆ U.biUnion (fun u => (endsAt p.adj Q u).image Prod.fst) := by
    intro e he
    obtain ⟨he,b,hb⟩ := mem_filter.mp he
    refine mem_biUnion.mpr ⟨p.adj e b,mem_inter.mpr ⟨mem_insert_of_mem (node he b),hb⟩,?_⟩
    exact mem_image.mpr ⟨(e,b),mem_filter.mpr ⟨mem_product.mpr ⟨he,mem_univ _⟩,rfl⟩,rfl⟩
  refine (card_le_card hl).trans (card_biUnion_le.trans ?_)
  have hu (u) (_ : u ∈ U) :
      ((endsAt p.adj Q u).image Prod.fst).card ≤ 2 :=
    card_image_le.trans ((count_ends _ _ _).le.trans (p.degree_two Q u))
  simpa only [sum_const,smul_eq_mul] using sum_le_sum hu

noncomputable def bad (X : Finset V) (S A : Finset E) :=
  A ∪ p.incident X S

lemma bad_bound (X : Finset V) (S A : Finset E) (v : V)
    (h1 : (piece p.adj S v ∩ A).card ≤ 6*s)
    (h2 : (zone p.adj S v ∩ X).card ≤ 2+12*s) :
    (piece p.adj S v ∩ p.bad X S A).card ≤ 4+30*s := by
  let Q := piece p.adj S v
  have he : Q ∩ p.bad X S A ⊆ (Q ∩ A) ∪ p.incident X Q := by
    intro e he
    obtain ⟨he,h⟩ := mem_inter.mp he
    rcases mem_union.mp h with ha|hi
    · exact mem_union_left _ (mem_inter.mpr ⟨he,ha⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨he,(mem_filter.mp hi).2⟩)
  refine (card_le_card he).trans ((card_union_le _ _).trans ?_)
  have := p.incident_bound X S v
  unfold Q
  omega

end Incidence
end LinearArboricity.Terminal.Links
