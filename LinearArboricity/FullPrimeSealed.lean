import LinearArboricity.FullPrimeSlack
import LinearArboricity.PrimeDemand

/-! Hitting the closed components. At most two positions have been
taken by sockets, so the real graph retains the lower bound forty
in every closed component. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime.Marked

open Splitting Separation Signs Sockets

universe u

variable {V : Type u} [Fintype V] {k : ℕ} {G F H : SimpleGraph V}
    {X W Z : Finset V} {R C : V → Finset V} {f : V → Fin 3} {i : Fin 3}
    {σ : Spec V} {S : Bag V}

open Terminal Potential

variable {D : SimpleGraph V} {Y : Finset V} {p r : ℕ}

structure Tight (σ : Spec V) (S : Bag V) (H : SimpleGraph V) (R : V → Finset V) (k : ℕ) (W : Finset V) : Prop where
  inhabited : W.Nonempty
  full : ∀ x ∈ W, H.degree x + (row σ S x).card = 2*k
  closed : ∀ x ∈ W, ∀ y, H.Adj x y → y ∉ attached R x → y ∈ W

def Minimal (σ : Spec V) (S : Bag V) (H : SimpleGraph V) (R : V → Finset V) (k : ℕ) (W : Finset V) :=
  Tight σ S H R k W ∧ ∀ Z ⊆ W, Tight σ S H R k Z → W ⊆ Z

lemma Tight.smaller (h : Tight σ S H R k W) :
    ∃ Z ⊆ W, Minimal σ S H R k Z := by
  let B := W.powerset.filter (Tight σ S H R k)
  obtain ⟨Z,hZ,hmin⟩ := exists_min_image B Finset.card (show B.Nonempty from
    ⟨W,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩⟩)
  have he := mem_powerset.mp (mem_filter.mp hZ).1
  refine ⟨Z,he,(mem_filter.mp hZ).2,fun D hD hd => ?_⟩
  rw [eq_of_subset_of_card_le hD (hmin D (mem_filter.mpr
    ⟨mem_powerset.mpr (hD.trans he),hd⟩))]

lemma Minimal.unique (h : Minimal σ S H R k W) (h' : Minimal σ S H R k Z)
    {x : V} (hx : x ∈ W) (hx' : x ∈ Z) : W = Z := by
  have hh : Tight σ S H R k (W ∩ Z) := by
    refine ⟨⟨x,mem_inter.mpr ⟨hx,hx'⟩⟩,fun y hy => h.1.full _ (mem_inter.mp hy).1,?_⟩
    intro v hv u ha hn
    obtain ⟨hv,hv'⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨h.1.closed v hv u ha hn,h'.1.closed v hv' u ha hn⟩
  exact Subset.antisymm ((h.2 _ inter_subset_left hh).trans inter_subset_right)
    ((h'.2 _ inter_subset_right hh).trans inter_subset_left)

lemma opens (hs : F ≤ H) (hd : ∀ x, H.degree x + (row σ S x).card ≤ 2*k)
    (hc : ∀ x, (C x).card ≤ 2)
    (h : ∀ W, Minimal σ S H (request H C f i) k W →
      ∃ e ∈ candidates H W X, e ∉ F.edgeSet) :
    OpenSets σ S F (request F C f i) k := by
  intro U hu hf hc'
  have hdeg (x) (hx : x ∈ U) : H.degree x ≤ F.degree x := by
    have := hd x
    have := hf x hx
    omega
  have he (x) (hx : x ∈ U) : F.neighborFinset x = H.neighborFinset x :=
    eq_of_subset_of_card_le (fun _ ha => (mem_neighborFinset _ _ _).mpr
      (hs ((mem_neighborFinset _ _ _).mp ha))) (hdeg x hx)
  have ht (x) (hx : x ∈ U) (y) (ha : H.Adj x y) : F.Adj x y := by
    rw [← mem_neighborFinset,he x hx]
    exact (mem_neighborFinset _ _ _).mpr ha
  have ha : Tight σ S H (request H C f i) k U := by
    refine ⟨hu,fun x hx => le_antisymm (hd _) ((hf x hx).ge.trans
      (Nat.add_le_add_right (degree_le_of_le hs) _)),?_⟩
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

lemma Tight.many (h : Tight σ S H R k W) (hp : Transfer.Large r p)
    (hS : Small σ S 2) (hr : Request H R k) (hk : 100 ≤ k)
    (hs : H ≤ D)
    (hc : ∀ x, (Separation.critical H D univ X (fun _ => 0) (Free.girth p) x).card ≤ 2)
    (hb : ∀ x, degIn H Y x ≤ 10) :
    (p^Transfer.r0)^12 ≤ (candidates H W Y).card := by
  have hh (v) (hv : v ∈ W) : 40 ≤ degIn H W v := by
    have he : H.neighborFinset v ⊆ (H.neighborFinset v ∩ W) ∪ attached R v := by
      intro y hy
      by_cases ha : y ∈ attached R v
      · exact mem_union_right _ ha
      exact mem_union_left _ (mem_inter.mpr ⟨hy,h.closed v hv y ((mem_neighborFinset _ _ _).mp hy) ha⟩)
    have ht : 2*k ≤ degIn H W v + (attached R v).card + 2 :=
      (h.full _ hv).ge.trans (Nat.add_le_add ((card_le_card he).trans (card_union_le _ _))
        (by exact_mod_cast hS.site v))
    apply Nat.cast_le (α := ℝ) |>.mp
    have hu := (Nat.cast_le (α := ℝ)).mpr ht
    have hx := (Nat.cast_le (α := ℝ)).mpr hk
    push_cast at hu hx ⊢
    linarith only [hr.load v,hu,hx]
  have hw : 40 * W.card ≤ ∑ v ∈ W, degIn H W v := by
    simpa only [sum_const,smul_eq_mul,mul_comm] using sum_le_sum hh
  have hW : (p^Transfer.r0)^12 ≤ W.card := by
    by_contra! hsmall
    have ht := sparse_positions (full_kernel D) (G := H) (fun _ _ _ _ ha => hs ha) hc
      (Nat.mul_div_le (Free.girth p) 2) (hsmall.trans_le (large_window hp))
    have := card_pos.mpr h.inhabited
    omega
  have he : ∑ v ∈ W, degIn H Y v ≤ 10*W.card :=
    (sum_le_sum (fun v _ => hb v)).trans_eq (by rw [sum_const,smul_eq_mul,mul_comm])
  have := clean_count H W Y
  omega


end LinearArboricity.Payment.Prime.Marked
