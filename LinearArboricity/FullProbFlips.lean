import LinearArboricity.FullProbSplit

/-! A choice of sign per walk determines the signs on individual
edges. Nonempty walks in this partition are distinct because no edge
name is repeated. -/

open Finset
open scoped Classical

namespace LinearArboricity.FullProb

open Signs

variable {V E : Type*} {g : Ends E V} {S : Finset E} {c : Ends E Bool} {P : V → Prop} {x : V}

abbrev Blocks (E : Type*) := List (List (Signed E))

def Assigned (B : Blocks E) (u : List (Signed E) → Bool) (f : E → Bool) :=
  ∀ r ∈ B, ∀ a ∈ r, f a.1.1 = (u r == a.2)

lemma assigned {B : Blocks E} {u : List (Signed E) → Bool} {f : E → Bool}
    (h : ∀ a ∈ applyFlips u B, f a.1.1 = a.2) : Assigned B u f := by
  intro r hr a ha
  apply h (a.1,u r == a.2)
  exact List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,List.mem_map.mpr ⟨a,ha,rfl⟩⟩

lemma free_flips {B : Blocks E} (hn : (project B.flatten).Nodup)
    (hs : (project B.flatten).toFinset = S) (hc : ∀ r ∈ B, Clean P g c r)
    (u : List (Signed E) → Bool) :
    ∃ f, Assigned B u f ∧ ∀ y, ¬P y → ∑ e ∈ S, contribution g c y e (f e) = 0 := by
  have hh : project (applyFlips u B) = project B.flatten ∧
      ∀ y, ¬P y → total g c y (applyFlips u B) = 0 := by
    clear hs hn
    induction B with
    | nil => exact ⟨rfl,by simp [total,applyFlips]⟩
    | cons r rs ih =>
      obtain ⟨he,hz⟩ := ih (fun q hq => hc q (List.mem_cons_of_mem _ hq))
      have ht : applyFlips u (r::rs) = flip (u r) r ++ applyFlips u rs := rfl
      rw [ht,List.flatten_cons,project_append,project_flip,he,project_append]
      exact ⟨rfl,fun y hy => by rw [total_append,total_flip,(hc r (by simp)).2 y hy,
        hz y hy,mul_zero,add_zero]⟩
  obtain ⟨f,hf,hg⟩ := decode_sum (p := applyFlips u B) (hh.1.symm ▸ hn)
    (by rw [hh.1,hs]) g c
  exact ⟨f,assigned hf,fun y hy => (hg y).trans (hh.2 y hy)⟩

noncomputable def retain (B : Blocks E) := B.filter fun r => r ≠ []

lemma flatten_retain (B : Blocks E) : (retain B).flatten = B.flatten := by
  induction B with
  | nil => rfl
  | cons p B ih =>
    unfold retain at ih ⊢
    by_cases h : p = [] <;> simpa [h] using ih

lemma rooted_leaf (hc : ConnectedAt g S x) {y : V} (hy : degree g S y = 1) [Fintype V] :
    ConnectedAt g S y := by
  intro T ht hang
  apply hc T _ hang
  by_contra hn
  have hm : ∀ e ∈ S, ∀ b, g e b ∈ Tᶜ := by
    refine hc _ (mem_compl.mpr hn) ?_
    intro e he b hb
    refine mem_compl.mpr fun hh => mem_compl.mp hb ?_
    simpa only [Bool.not_not] using hang e he (!b) hh
  have hz : degree g S y = 0 := by
    refine sum_eq_zero fun e he => ?_
    have hne (b) : g e b ≠ y := fun hh => mem_compl.mp (hm e he b) (hh.symm ▸ ht)
    simp [inc,hne]
  omega

end LinearArboricity.FullProb
