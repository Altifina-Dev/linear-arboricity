import LinearArboricity.PaymentBoardLabels

/-! Each virtual label uses exactly one occupied coarse position.
This is a bijection for the incidences at a fixed vertex of one
body, and an injection into the nonreal positions at either copy. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential Body

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

namespace First

lemma tag_eq {z w : Tag b i} (hj : z.1 = w.1) (he : z.2.1.val = w.2.1.val)
    (hd : z.2.2 = w.2.2) : z = w := by
  rcases z with ⟨j,e,r⟩
  rcases w with ⟨l,f,t⟩
  change j = l at hj
  subst l
  exact congrArg (Sigma.mk j) (Prod.ext (Subtype.ext he) hd)

lemma tag_id {z w : Tag b i} (he : z.2.1.val = w.2.1.val) : z.1 = w.1 := by
  have hh := (tagged_edge z).2
  have hu := (tagged_edge w).2
  rw [← he] at hu
  generalize z.2.1.val = e at hh hu
  induction e using Sym2.inductionOn with
  | _ x y =>
    exact Subtype.ext (b.prepared.bundle.family.unique _ z.1.property _ w.1.property x y hh hu)

lemma invisible (z : Tag b i) : z.2.1.val ∉ edgeList (b.real i) := by
  intro hh
  have ht := mem_list.mp (real_sub b i hh)
  have he := (tagged_edge z).2
  generalize z.2.1.val = e at ht he
  induction e using Sym2.inductionOn with
  | _ x y => exact b.prepared.bundle.apart _ z.1.property x y ht he

variable (D) (o : V → V → Bool)

lemma tag_direction (h : DirectedSet (b.E i) o) (z : Tag b i) :
    o ((labels D o).vtx z) ((labels D o).vtx (flip z)) = z.2.2 :=
  h.oriented (tagged_edge z).1 _

lemma number_eq (h : DirectedSet (b.E i) o) (j : b.BodyID) (g : UnitGroup) (v : V) :
    number (labels D o) j g v = b.tags j i v := by
  letI : DecidableEq b.BodyID := Classical.typeDecidableEq _
  letI : DecidableEq UnitGroup.{u} := Classical.typeDecidableEq _
  letI : DecidableEq (Tag b i) := Classical.typeDecidableEq _
  unfold number pile
  rw [card_image_of_injective _ Sum.inr_injective]
  change _ = (virtual b i j).degree v
  rw [← card_incidenceFinset_eq_degree,incidenceFinset_eq_filter]
  refine card_bij (fun z _ => z.2.1.val) ?_ ?_ ?_
  · intro z hz
    obtain ⟨_,hj,_,hv⟩ := mem_filter.mp hz
    change z.1 = j at hj
    subst j
    refine mem_filter.mpr ⟨z.2.1.property,?_⟩
    dsimp only
    rw [← tag_pair D o z,hv]
    simp
  · intro z hz w hw he
    have hu := (mem_filter.mp hz).2.2.2.trans (mem_filter.mp hw).2.2.2.symm
    have hs := (tag_pair D o z).trans (he.trans (tag_pair D o w).symm)
    have hv : (labels D o).vtx (flip z) = (labels D o).vtx (flip w) := by
      rcases Sym2.eq_iff.mp hs with hh|hh
      · exact hh.2
      · exact hh.2.trans (hu.symm.trans hh.1)
    refine tag_eq (tag_id he) he ?_
    have ht := tag_direction D o h z
    rw [hu,hv,tag_direction D o h w] at ht
    exact ht.symm
  · intro e he
    obtain ⟨he,hv⟩ := mem_filter.mp he
    let a : RealEdge (virtual b i j) := ⟨e,he⟩
    obtain ⟨t,ht⟩ : ∃ t, extremity o t e = v := by
      rw [← extremity_edge o false e] at hv
      rcases Sym2.mem_iff.mp hv with h|h
      · exact ⟨false,h.symm⟩
      · exact ⟨true,h.symm⟩
    exact ⟨⟨j,a,t⟩,mem_filter.mpr ⟨mem_univ _,rfl,Subsingleton.elim _ _,ht⟩,rfl⟩

lemma fit (h : Quota (b.E i) o (b.ks.get i)) :
    Fits (labels D o) (fun _ => edgeList (b.real i)) (fun _ => o) (b.ks.get i) := by
  letI : DecidableEq UnitGroup.{u} := Classical.typeDecidableEq _
  intro g v y
  let R := occupied (edgeList (b.real i)) o v y
  let S := occupied (b.E i) o v y
  have hs : R ⊆ S := occupied_sub (real_in b i)
  have hh : (stripe (labels D o) g v y).card ≤ (S \ R).card := by
    refine card_le_card_of_injOn (fun z => z.2.1.val) ?_ ?_
    · intro z hz
      obtain ⟨_,_,hv,hy⟩ := mem_filter.mp hz
      change z.2.2 = y at hy
      subst y
      exact mem_sdiff.mpr ⟨mem_occupied.mpr ⟨(tagged_edge z).1,hv⟩,
        fun h => invisible z (mem_occupied.mp h).1⟩
    · intro z hz w hw he
      exact tag_eq (tag_id he) he ((mem_filter.mp hz).2.2.2.trans (mem_filter.mp hw).2.2.2.symm)
  exact (Nat.add_le_add_left hh R.card).trans
    ((by rw [add_comm,card_sdiff_add_card_eq_card hs] : R.card + (S \ R).card ≤ S.card).trans
      (h.size v y))

end First
end LinearArboricity.Channel
