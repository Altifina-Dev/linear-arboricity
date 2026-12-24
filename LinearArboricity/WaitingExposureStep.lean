import LinearArboricity.WaitingExposure

/-! A transfer step of the exposure calculation for a real group
or for its restriction to the kernel. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Transfer
open Cycles Waiting

universe u

attribute [local instance 2500] Body.adjDec

variable {V : Type u} [Fintype V] {I : Type*}
    {G M H : SimpleGraph V} {d : ℕ} {P : Finset (Sym2 V)}
    {ψ : I → ↥P → ℝ} {T : Finset (Finset V)} {B : Finset ↥P} {X : Finset V}
    {v : V} {k x s t l : ℕ} {L A : ℝ}

def moved (B : Finset ↥P) : SimpleGraph V := joins ⊥ (pick B) univ

lemma moved_adj (h : Eligible G M P d) {x y : V} :
    (moved B).Adj x y ↔ ∃ e ∈ B, e.val = s(x,y) := by
  rw [← mem_edgeSet, moved, mem_joins (h.diag B)]
  constructor
  · rintro (hh | ⟨e, _, he⟩)
    · exact False.elim hh
    · exact ⟨e.val, e.property, he⟩
  · rintro ⟨e, he, he'⟩
    exact .inr ⟨⟨e, he⟩, mem_univ _, he'⟩

lemma Round.moved_degree (a : Round G M P ψ T d B) (h : Eligible G M P d) (v : V) :
    (moved B).degree v ≤ 1 := by
  refine card_le_one.mpr ?_
  intro x hx y hy
  obtain ⟨e, he, heq⟩ := (moved_adj h).mp ((mem_neighborFinset _ _ _).mp hx)
  obtain ⟨f, hf, hfq⟩ := (moved_adj h).mp ((mem_neighborFinset _ _ _).mp hy)
  have he' : e ∈ B.filter (fun i => v ∈ i.val) := mem_filter.mpr
    ⟨he, heq.symm ▸ Sym2.mem_mk_left _ _⟩
  have hf' : f ∈ B.filter (fun i => v ∈ i.val) := mem_filter.mpr
    ⟨hf, hfq.symm ▸ Sym2.mem_mk_left _ _⟩
  have heq' : e = f := card_le_one.mp (a.incident v) _ he' _ hf'
  exact Sym2.congr_right.mp (heq.symm.trans (heq' ▸ hfq))

lemma Round.retain (a : Round G M P ψ T d B) (h : Eligible G M P d)
    (H : SimpleGraph V) (v : V) :
    H.degree v ≤ (H \ moved B).degree v + 1 := by
  have hs : H.neighborFinset v ⊆
      (H \ moved B).neighborFinset v ∪ (moved B).neighborFinset v := by
    intro w hw
    by_cases hh : (moved B).Adj v w
    · exact mem_union_right _ ((mem_neighborFinset _ _ _).mpr hh)
    · exact mem_union_left _ ((mem_neighborFinset _ _ _).mpr
        ⟨(mem_neighborFinset _ _ _).mp hw, hh⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (a.moved_degree h v) _))

lemma Round.gain (a : Round G M P ψ T d B) (h : Eligible G M P d)
    (hs : M ≤ G) (hh : H ≤ G) (X : Finset V) (v : V) :
    degIn (H \ moved B) (X ∪ blocked M B) v ≤ degIn H X v + 4 := by
  have hu : degIn H (X ∪ blocked M B) v ≤ degIn H X v + degIn H (blocked M B) v :=
    by exact_mod_cast Waiting.degIn_union H X (blocked M B) v
  refine le_trans ?_ (hu.trans (Nat.add_le_add_left (a.neighbors h hs hh v) _))
  refine card_le_card (inter_subset_inter ?_ (Subset.refl _))
  intro w hw
  exact (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hw).1

lemma Round.kernel_step (a : Round G M P ψ T d B) (h : Eligible G M P d)
    (hs : M ≤ G) (hh : H ≤ G)
    (r : Exposure L A k x s t (H.degree v) (degIn H X v))
    (low : 6 * L^3 ≤ (H \ moved B).degree v) :
    Exposure L A k x s (t+1) ((H \ moved B).degree v)
      (degIn (H \ moved B) (X ∪ blocked M B) v) := by
  refine r.transfer (a.retain h H v) (a.gain h hs hh X v) low ?_
  exact (card_le_card inter_subset_left).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))

lemma Round.group_step (a : Round G M P ψ T d B) (h : Eligible G M P d)
    (hs : M ≤ G) (hh : H ≤ G)
    (r : Exposure L A k x s t l (degIn H X v))
    (low : 6 * L^3 ≤ l) (high : H.degree v ≤ 2*l) :
    Exposure L A k x s (t+1) l (degIn (H \ moved B) (X ∪ blocked M B) v) := by
  refine r.transfer (Nat.le_succ _) (a.gain h hs hh X v) low ?_
  have hsub : H \ moved B ≤ H := fun _ _ he => he.1
  exact (card_le_card inter_subset_left).trans ((degree_le_of_le hsub).trans high)

end LinearArboricity.Transfer
