import LinearArboricity.PrimeDeal
import LinearArboricity.ComponentHits

/-! Consider only the graph of positions not in requests. Every
closed set of full vertices contains a minimal one. Removing an
edge there ensures that no closed set stays full. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Separation

universe u

variable {V : Type u} [Fintype V] {k : ℕ} {G F H : SimpleGraph V}
    {X W Z : Finset V} {R C : V → Finset V} {f : V → Fin 3} {i : Fin 3}

structure Tight (H : SimpleGraph V) (R : V → Finset V) (k : ℕ) (W : Finset V) : Prop where
  inhabited : W.Nonempty
  full : ∀ x ∈ W, H.degree x = 2*k
  closed : ∀ x ∈ W, ∀ y, H.Adj x y → y ∉ attached R x → y ∈ W

def Minimal (H : SimpleGraph V) (R : V → Finset V) (k : ℕ) (W : Finset V) :=
  Tight H R k W ∧ ∀ Z ⊆ W, Tight H R k Z → W ⊆ Z

lemma Tight.smaller (h : Tight H R k W) :
    ∃ Z ⊆ W, Minimal H R k Z := by
  let S := W.powerset.filter (Tight H R k)
  obtain ⟨Z,hZ,hmin⟩ := exists_min_image S Finset.card (show S.Nonempty from
    ⟨W,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩⟩)
  have he := mem_powerset.mp (mem_filter.mp hZ).1
  refine ⟨Z,he,(mem_filter.mp hZ).2,fun D hD hd => ?_⟩
  rw [eq_of_subset_of_card_le hD (hmin D (mem_filter.mpr
    ⟨mem_powerset.mpr (hD.trans he),hd⟩))]

lemma Minimal.unique (h : Minimal H R k W) (h' : Minimal H R k Z)
    {x : V} (hx : x ∈ W) (hx' : x ∈ Z) : W = Z := by
  have hh : Tight H R k (W ∩ Z) := by
    refine ⟨⟨x,mem_inter.mpr ⟨hx,hx'⟩⟩,fun y hy => h.1.full _ (mem_inter.mp hy).1,?_⟩
    intro v hv u ha hn
    obtain ⟨hv,hv'⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨h.1.closed v hv u ha hn,h'.1.closed v hv' u ha hn⟩
  exact Subset.antisymm ((h.2 _ inter_subset_left hh).trans inter_subset_right)
    ((h'.2 _ inter_subset_right hh).trans inter_subset_left)

lemma fewer (hs : F ≤ H) (hc : ∀ x, (C x).card ≤ 2) (x : V) :
    request F C f i x ⊆ request H C f i x := by
  intro y hy
  obtain ⟨ha,hb,hf⟩ := mem_request hy
  have hh : F.neighborFinset x ∩ C x ⊆ H.neighborFinset x ∩ C x :=
    inter_subset_inter (fun _ hz => (mem_neighborFinset _ _ _).mpr
      (hs ((mem_neighborFinset _ _ _).mp hz))) (Subset.refl _)
  have ht : (H.neighborFinset x ∩ C x).card = 2 := by
    refine le_antisymm ((card_le_card inter_subset_right).trans (hc x))
      (le_trans ?_ (card_le_card hh))
    unfold request at hy
    split at hy
    · rename_i h
      exact h.2.ge
    · exact (notMem_empty _ hy).elim
  rw [request,if_pos ⟨hf,ht⟩]
  exact hh (mem_inter.mpr ⟨ha,hb⟩)

lemma opens (hs : F ≤ H) (hd : ∀ x, H.degree x ≤ 2*k)
    (hc : ∀ x, (C x).card ≤ 2)
    (h : ∀ W, Minimal H (request H C f i) k W →
      ∃ e ∈ candidates H W X, e ∉ F.edgeSet) :
    OpenSets F (request F C f i) k := by
  intro U hu hf hc'
  have he (x) (hx : x ∈ U) : F.neighborFinset x = H.neighborFinset x :=
    eq_of_subset_of_card_le (fun _ ha => (mem_neighborFinset _ _ _).mpr
      (hs ((mem_neighborFinset _ _ _).mp ha))) ((hd _).trans (hf x hx).ge)
  have ht (x) (hx : x ∈ U) (y) (ha : H.Adj x y) : F.Adj x y := by
    rw [← mem_neighborFinset,he x hx]
    exact (mem_neighborFinset _ _ _).mpr ha
  have ha : Tight H (request H C f i) k U := by
    refine ⟨hu,fun x hx => le_antisymm (hd _) ((hf x hx).ge.trans (degree_le_of_le hs)),?_⟩
    intro x hx y hy hn
    refine hc' _ hx _ (ht _ hx _ hy) ?_
    intro hxy
    exact hn (mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hxy).2).imp
      (fun hv => fewer hs hc _ hv) (fun hv => fewer hs hc _ hv)⟩)
  obtain ⟨Z,hz,hh⟩ := ha.smaller
  obtain ⟨e,he,hn⟩ := h Z hh
  obtain ⟨x,y,rfl⟩ : ∃ x y, e = s(x,y) := Sym2.inductionOn e fun x y => ⟨x,y,rfl⟩
  have ha : (Cycles.keep H (· ∈ Z \ X)).Adj x y := mem_edgeFinset.mp he
  exact hn (ht x (hz (mem_sdiff.mp ha.2.1).1) y ha.1)

end LinearArboricity.Payment.Prime
