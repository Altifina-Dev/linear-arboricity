import LinearArboricity.WaitingSteps

/-! Segment representatives used for every path of a color and
the number of tests that read a given hub. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Sequence Directions Trace Signs

universe u

variable {V W : Type u} {E U : Type*} [Fintype W] [Fintype V] {G : SimpleGraph W}
    {H : SimpleGraph V} {b M r l N D : ℕ} {g : Ends E V} {R S : Finset E}

omit [Fintype W] [Fintype V] in
lemma represents {B : Board G (Label E)} (R' : Raw B E U l M) (b : ℕ)
    (g : Ends E V) (R : Finset E) (r : ℕ) :
    FragmentPlan.Represents (g := g) (R := R) (r := r) R' b
      (steps (G := G) (b := b) g R r R'.id) := by
  intro P hp _ j hj
  have hh := (Nat.mul_le_mul_right b (mem_range.mp hj)).trans (Nat.div_mul_le_self l b)
  rw [Nat.succ_mul] at hh
  let Q := P.segment (j*b) (j*b+b) (hh.trans_eq hp.symm)
  have he : Q.len = b := by simp [Q,Sequence.segment]
  let i : Segment G b := ⟨encode b Q,Q,he,rfl⟩
  have hi : (rep i).len = b := rep_bad i
  obtain ⟨_,ha⟩ := encode_injective hi.le he.le (rep_encode i)
  have hu (k) (hk : k ∈ range b) : (rep i).edge k = P.edge (j*b+k) :=
    Board.edge_agree ha ((mem_range.mp hk).trans_eq hi.symm)
  refine ⟨i,?_⟩
  ext e
  simp only [steps,segmentEdges,block,mem_image,mem_filter]
  constructor
  · rintro ⟨k,⟨hk,ho⟩,h⟩
    rw [hu _ hk] at ho h
    exact ⟨k,⟨hk,ho⟩,h⟩
  · rintro ⟨k,⟨hk,ho⟩,h⟩
    rw [← hu _ hk] at ho h
    exact ⟨k,⟨hk,ho⟩,h⟩

omit [Fintype W] in
lemma degree_bound (hs : R ⊆ S) (v : V) :
    (graph g R).degree v ≤ Signs.degree g S v := by
  rw [← card_neighborFinset_eq_degree,← count_ends]
  refine card_le_card_of_surjOn (Signs.head g) ?_
  intro u hu
  obtain ⟨d,hd,h1,h2,_⟩ := dart ((mem_neighborFinset _ _ _).mp hu)
  exact ⟨d,mem_filter.mpr ⟨mem_product.mpr ⟨hs hd,mem_univ _⟩,h1⟩,h2⟩

omit [Fintype W] in
lemma exact_starts (hg : Girth H b) {F : Finset (Sym2 V)}
    (hs : ∀ e ∈ F, e ∈ H.edgeSet) (hf : F.card ≤ b) (large : V → Prop) :
    ∃ (T : SegmentTest V b) (a : Sym2 V → V), Oriented large F T a ∧
      ∀ v ∈ T.starts, ∃ w, s(v,w) ∈ F := by
  obtain ⟨T,a,ho⟩ := oriented_test hg hs hf (fun v => large v ∧ ∃ w, s(v,w) ∈ F)
  refine ⟨T,a,⟨ho.inj,ho.ends,fun _ hv => (ho.starts _ hv).1,?_⟩,
    fun _ hv => (ho.starts _ hv).2⟩
  intro u v he
  rcases ho.direction _ _ he with h|h
  · exact .inl ⟨h.1,fun hu => h.2 ⟨hu,v,he⟩⟩
  · exact .inr ⟨h.1,fun hv => h.2 ⟨hv,u,by rwa [Sym2.eq_swap]⟩⟩

variable {I : Type*} [Fintype I] {F : I → Finset (Sym2 V)} {T : I → SegmentTest V b}

omit [Fintype W] in
lemma starts_bound (hs : ∀ i, ∀ e ∈ F i, e ∈ H.edgeSet)
    (ht : ∀ i, ∀ v ∈ (T i).starts, ∃ w, s(v,w) ∈ F i)
    (hd : ∀ v, H.degree v ≤ D)
    (hf : ∀ e, (univ.filter fun i => e ∈ F i).card ≤ N) (v : V) :
    (univ.filter fun i => v ∈ (T i).starts).card ≤ D*N := by
  let B w := univ.filter fun i => s(v,w) ∈ F i
  have hh : (univ.filter fun i => v ∈ (T i).starts) ⊆ (H.neighborFinset v).biUnion B := by
    intro i hi
    obtain ⟨w,hw⟩ := ht i v (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨w,(mem_neighborFinset _ _ _).mpr (hs i _ hw),
      mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  refine (card_le_card hh).trans (card_biUnion_le.trans ?_)
  have hu := sum_le_sum (s := H.neighborFinset v) fun w _ => hf s(v,w)
  rw [sum_const,smul_eq_mul,card_neighborFinset_eq_degree] at hu
  exact hu.trans (Nat.mul_le_mul_right _ (hd v))

end LinearArboricity.Terminal.Links
