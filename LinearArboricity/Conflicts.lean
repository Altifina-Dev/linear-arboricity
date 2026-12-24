import LinearArboricity.Critical
import LinearArboricity.ChoiceConcentrate

/-! Scheduling the conflicts of §9.2.4. Only conflicts with an arrival
contribute to the load at a target. They induce a matching in the
conflict graph. All the remaining vertices can be colored greedily
at the end. This avoids decomposing the conflict graph into paths. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Separation

universe u

variable {V : Type u} [Fintype V] {C : V → Finset V} {k : ℕ} {u v w : V}

structure Conflicts (C : V → Finset V) (k : ℕ) : Prop where
  size : ∀ u, (C u).card ≤ 2
  simple : ∀ u, u ∉ C u
  degree : ∀ v, (univ.filter fun u => v ∈ C u).card ≤ 2*k

noncomputable def shared (C : V → Finset V) (u : V) :=
  (C u).filter fun v => u ∈ C v

noncomputable def live (C : V → Finset V) :=
  univ.filter fun u => ∃ v ∈ C u, u ∉ C v

noncomputable def arrivals (C : V → Finset V) (v : V) :=
  univ.filter fun u => v ∈ C u ∧ u ∉ C v

noncomputable def block (C : V → Finset V) (u : V) :=
  insert u (shared C u ∩ live C)

omit [Fintype V] in
theorem shared_comm : u ∈ shared C v ↔ v ∈ shared C u := by simp [shared,and_comm]

theorem Conflicts.live_degree (h : Conflicts C k) (hu : u ∈ live C) :
    (shared C u).card ≤ 1 := by
  obtain ⟨v,hv,hv'⟩ := (mem_filter.mp hu).2
  have hn : v ∉ shared C u := fun hy => hv' (mem_filter.mp hy).2
  have hs : insert v (shared C u) ⊆ C u :=
    insert_subset hv (filter_subset _ _)
  have he := (card_le_card hs).trans (h.size u)
  rw [card_insert_of_notMem hn] at he
  omega

theorem Conflicts.block_size (h : Conflicts C k) (hu : u ∈ live C) :
    (block C u).card ≤ 2 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_le_card inter_subset_left).trans (h.live_degree hu)) 1)

theorem Conflicts.block_pair (h : Conflicts C k) (hu : u ∈ live C) (hv : v ∈ live C)
    (he : v ∈ shared C u) : block C u = {u,v} := by
  have hh : shared C u ∩ live C = {v} := by
    ext x
    exact ⟨fun hx => mem_singleton.mpr (card_le_one.mp (h.live_degree hu)
      x (mem_inter.mp hx).1 v he),fun hx => (mem_singleton.mp hx).symm ▸ mem_inter.mpr ⟨he,hv⟩⟩
  rw [block,hh]

theorem Conflicts.arrive (h : Conflicts C k) (v : V) :
    (arrivals C v).card ≤ 2*k := by
  apply le_trans _ (h.degree v)
  apply card_le_card
  intro u hu
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.1⟩

theorem arrival_live (hu : u ∈ arrivals C v) : u ∈ live C :=
  mem_filter.mpr ⟨mem_univ _,v,(mem_filter.mp hu).2⟩

noncomputable def inputs (C : V → Finset V) (v : V) :=
  (arrivals C v).image (block C)

theorem Conflicts.read (h : Conflicts C k) (v : V) :
    (inputs C v).card ≤ 2*k := card_image_le.trans (h.arrive v)

theorem Conflicts.column (h : Conflicts C k) (B : Finset V) :
    (univ.filter fun v => B ∈ inputs C v).card ≤ 4 := by
  let A := univ.filter fun v => B ∈ inputs C v
  rcases A.eq_empty_or_nonempty with ha | ⟨v,hv⟩
  · rw [show (univ.filter fun v => B ∈ inputs C v) = ∅ from ha]
    simp
  obtain ⟨u,hu,he⟩ := mem_image.mp (mem_filter.mp hv).2
  have hb : B.card ≤ 2 := he ▸ h.block_size (arrival_live hu)
  have hc : A ⊆ B.biUnion C := by
    intro w hw
    obtain ⟨z,hz,hz'⟩ := mem_image.mp (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨z,hz' ▸ mem_insert_self _ _,(mem_filter.mp hz).2.1⟩
  apply le_trans ((card_le_card hc).trans card_biUnion_le)
  apply le_trans (sum_le_sum (fun i (_ : i ∈ B) => h.size i))
  rw [sum_const,smul_eq_mul]
  omega

end LinearArboricity.Separation
