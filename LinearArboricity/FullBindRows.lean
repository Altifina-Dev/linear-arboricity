import LinearArboricity.FullBindComponent
import LinearArboricity.TurnMass

/-! Only the first two vacancies may be sockets. Every further
vacancy leads to an unconstrained vertex. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Sockets.Bind
open Signs Fragments Separation Splitting
open Channel Channel.Turn

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

variable {g : Wiring I V k} {S : Finset (Dart I V U J k)}
    {i : I} {x y : V} {j : J} {X : Finset V} {e : Sym2 V}

variable (c : Component (tether g l R) (wires l H k) S)
include c

theorem row_col {z : U} (hz : z ∈ rows l i x) :
    x ∈ vertices g l R S i ↔ l.col z ∈ family g l R S i := by
  obtain ⟨hi,hx⟩ := (mem_filter.mp hz).2
  subst i x
  have hw : (Sum.inl z : Dart I V U J k) ∈ wires l H k := mem_wires.mpr trivial
  constructor
  · intro hx
    have hm := c.closed _ (mem_filter.mp hx).2 _ hw false rfl
    exact mem_filter.mpr ⟨mem_univ _,_,hm,true,rfl⟩
  · intro hj
    have hm := c.closed _ (mem_filter.mp hj).2 _ hw true rfl
    exact mem_filter.mpr ⟨mem_univ _,_,hm,false,rfl⟩

theorem no_outer (hj : j ∈ family g l R S i) (hx : x ∉ vertices g l R S i) :
    number l j i x = 0 := by
  rw [number_row,card_eq_zero,eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨hu,rfl⟩ := mem_filter.mp hz
  exact hx ((row_col c hu).mpr hj)

theorem row_mass (hx : x ∈ vertices g l R S i) :
    ∑ j ∈ family g l R S i, number l j i x = (rows l i x).card := by
  rw [sum_subset (subset_univ (family g l R S i)) (f := fun j => number l j i x) (by
    intro j _ hj
    change number l j i x = 0
    rw [number_row,card_eq_zero,eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨hu,rfl⟩ := mem_filter.mp hz
    exact hj ((row_col c hu).mp hx))]
  simp only [number_row,card_filter]
  rw [sum_comm]
  simp

theorem filled (a : Bonds g l H) (hx : x ∈ vertices g l R S i)
    (hh : ¬ Incident (tether g l R) S (idle i)) :
    2*k ≤ (H i).degree x + (rows l i x).card + 2 := by
  by_contra! h
  have hp : 2 < 2*k := by omega
  let t : Fin (2*k) := ⟨2,hp⟩
  have ht : t.val < gaps l H k i x := by unfold t gaps; dsimp; omega
  have hw : vacancy k i x t ∈ wires l H k := mem_wires.mpr ht
  have he := c.closed _ (mem_filter.mp hx).2 _ hw false rfl
  exact hh ⟨_,he,true,by simp [vacancy,tether,landing,a.few i x t ht le_rfl]⟩

theorem plain_degree (hx : x ∈ vertices g l R S i) :
    (H i).degree x ≤ degIn (plain (H i) (R i)) (vertices g l R S i) x +
      (attached (R i) x).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro y hy
  by_cases hh : y ∈ attached (R i) x
  · exact mem_union_right _ hh
  have hh' : (plain (H i) (R i)).Adj x y := by
    refine ⟨(mem_neighborFinset _ _ _).mp hy,?_⟩
    simpa [attached] using hh
  exact mem_union_left _ (mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hh',closed c hx hh'⟩)

theorem supply (a : Bonds g l H) (h : Suitable l H R o k) (hk : 1000 ≤ (k:ℝ)) (hx : x ∈ vertices g l R S i)
    (hh : ¬ Incident (tether g l R) S (idle i)) :
    49/100 * (k:ℝ) ≤ ((degIn (plain (H i) (R i)) (vertices g l R S i) x +
      ∑ j ∈ family g l R S i, number l j i x : ℕ) : ℝ) := by
  rw [row_mass c hx,Nat.cast_add]
  have hc := (Nat.cast_le (α := ℝ)).mpr (plain_degree c hx)
  have he := (Nat.cast_le (α := ℝ)).mpr (filled c a hx hh)
  push_cast at hc he
  linarith only [hc,he,hk,(h.asks i).load x]


end LinearArboricity.Sockets.Bind
