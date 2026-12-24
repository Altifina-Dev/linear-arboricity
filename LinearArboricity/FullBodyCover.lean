import LinearArboricity.FullBodyPrepared

/-! The exact component-size formulation of the receiver lemma.
The blocked set in the construction can also contain one-edge
components. Only vertices on two-edge components are counted here. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cover

universe u

variable {V : Type u} [Fintype V] {G H B N : SimpleGraph V} {d : ℕ}
    {A : Finset (Finset V)} {X : Finset V} {v u : V}

noncomputable def componentEdges (H : SimpleGraph V) (v : V) :=
  H.edgeFinset.filter fun e => ∀ x ∈ e, H.Reachable v x

lemma leaf_reached (hu : H.Reachable v u) (hs : ∀ w, H.Adj u w → H.degree w ≤ 1) :
    ∀ x, H.Reachable v x → x = u ∨ H.Adj u x := by
  intro x hx
  have hh := hu.symm.trans hx
  clear hx
  rw [reachable_iff_reflTransGen] at hh
  induction hh with
  | refl => exact Or.inl rfl
  | @tail a b _ hab ih =>
    rcases ih with rfl|ha
    · exact Or.inr hab
    · exact Or.inl (card_le_one.mp (hs a ha) _ ((mem_neighborFinset _ _ _).mpr hab)
        _ ((mem_neighborFinset _ _ _).mpr ha.symm))

lemma size_at (hu : H.Reachable v u) (hs : ∀ w, H.Adj u w → H.degree w ≤ 1) :
    (componentEdges H v).card = H.degree u := by
  have he : componentEdges H v = (H.neighborFinset u).image fun w => s(u,w) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      constructor
      · intro hh
        obtain ⟨he,hx⟩ := mem_filter.mp hh
        have hxy : H.Adj x y := mem_edgeFinset.mp he
        rcases leaf_reached hu hs x (hx _ (by simp)) with rfl|ha
        · exact mem_image.mpr ⟨y,(mem_neighborFinset _ _ _).mpr hxy,rfl⟩
        · have hy : y = u := card_le_one.mp (hs x ha) _ ((mem_neighborFinset _ _ _).mpr hxy)
            _ ((mem_neighborFinset _ _ _).mpr ha.symm)
          exact mem_image.mpr ⟨x,(mem_neighborFinset _ _ _).mpr ha,by rw [hy,Sym2.eq_swap]⟩
      · intro hh
        obtain ⟨w,hw,he⟩ := mem_image.mp hh
        rw [← he]
        have ha := (mem_neighborFinset _ _ _).mp hw
        refine mem_filter.mpr ⟨mem_edgeFinset.mpr ha,?_⟩
        intro z hz
        rcases Sym2.mem_iff.mp hz with rfl|rfl
        · exact hu
        · exact hu.trans ha.reachable
  rw [he,card_image_of_injective,card_neighborFinset_eq_degree]
  intro x y he
  rcases Sym2.eq_iff.mp he with h|h
  · exact h.2
  · exact h.2.trans h.1

lemma Initial.short_component (h : Initial G A d B N X) (x : V) :
    (componentEdges (B ⊔ N) x).card = 1 ∨ (componentEdges (B ⊔ N) x).card = 2 := by
  generalize he : B ⊔ N = H
  have sp (v) : 1 ≤ H.degree v := (h.spanning v).trans (degree_le_of_le he.le)
  have short (v w) (a : H.Adj v w) : H.degree v ≤ 1 ∨ H.degree w ≤ 1 :=
    (h.short v w (he.ge a)).imp (fun hh => (degree_le_of_le he.ge).trans hh)
      (fun hh => (degree_le_of_le he.ge).trans hh)
  have lin : IsLinearForest H := he ▸ h.linear
  by_cases hh : ∃ v, H.Reachable x v ∧ 1 < H.degree v
  · obtain ⟨v,hv,hd⟩ := hh
    right
    rw [size_at hv (fun _ hw => (short _ _ hw).resolve_left hd.not_ge)]
    exact le_antisymm (lin.2 v) hd
  · push Not at hh
    left
    rw [size_at (v := x) (u := x) (Reachable.refl _) (fun _ hw => hh _ hw.reachable)]
    exact le_antisymm (hh x (Reachable.refl _)) (sp _)

lemma Initial.single (h : Initial G A d B N X) (hx : v ∉ X) :
    (componentEdges (B ⊔ N) v).card = 1 := by
  generalize eq : B ⊔ N = H
  have hh (u) (hu : u ∈ N.support) : H.neighborFinset u = N.neighborFinset u := by
    ext z
    rw [mem_neighborFinset,mem_neighborFinset,← eq,sup_adj]
    exact or_iff_right (fun ha => Set.disjoint_left.mp h.separate ⟨z,ha⟩ hu)
  have he (u) (hu : u ∈ N.support) : H.degree u ≤ 1 := by
    rw [← card_neighborFinset_eq_degree,hh u hu,card_neighborFinset_eq_degree]
    exact h.matching u
  have hv := (h.clear _).mpr hx
  have hs : ∀ w, H.Adj v w → H.degree w ≤ 1 := by
    intro w hw
    have hu := (mem_neighborFinset _ _ _).mpr hw
    rw [hh _ hv,mem_neighborFinset] at hu
    exact he w ⟨v,hu.symm⟩
  rw [size_at (Reachable.refl _) hs]
  exact le_antisymm (he _ hv) ((h.spanning v).trans (degree_le_of_le eq.le))

theorem cover (hd : Large d) (hreg : G.IsRegularOfDegree d) (ha : ExteriorFamily A d) :
    ∃ H ≤ G, IsLinearForest H ∧ (∀ x, 1 ≤ H.degree x) ∧
      (∀ x, (componentEdges H x).card = 1 ∨ (componentEdges H x).card = 2) ∧
      ∀ S : Finset V, S ∈ A ∨ (∃ v, S = G.neighborFinset v) →
        ((S.filter fun x => (componentEdges H x).card = 2).card:ℝ) ≤
          (1 + S.card / (d:ℝ)) * (log d)^8 := by
  obtain ⟨B,N,X,h⟩ := initial hd hreg ha
  obtain ⟨H,he⟩ : ∃ H, B ⊔ N = H := ⟨_,rfl⟩
  refine ⟨H,he.ge.trans h.sub,he ▸ h.linear,fun v => (h.spanning v).trans (degree_le_of_le he.le),
    ?_,?_⟩
  · rw [← he]
    exact h.short_component
  rw [← he]
  intro S hs
  have hu : S ∈ given G A := by
    rcases hs with hs|⟨v,rfl⟩
    · exact mem_union_left _ hs
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ v))
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h.blocked _ hu)
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  refine mem_inter.mpr ⟨hx,?_⟩
  by_contra hn
  rw [h.single hn] at he
  contradiction

end LinearArboricity.Cover
