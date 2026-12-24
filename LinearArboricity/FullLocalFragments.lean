import LinearArboricity.FullLocalEnds

/-! Claim on fragments of the unremoved edges in §9.3.5. We
mark in half-blocks so that the six-block estimate on the uncut
links gives the three-block bound of the paper. The cost in each
of the two marking budgets changes by at most a constant factor. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs Directions Sequence Scale

variable {V E A : Type*} {g : Ends E V} {c : Ends E Bool}
    {X Y S R F : Finset E} {r b m n k N d K : ℕ} {u v : V} {e : E} {s : E → Bool}
    {hub large : V → Prop} {a : E → Bool} {π : Continuation V A} {x : V → A}

attribute [local instance 2500] sigmaEq

variable [Fintype V] [Fintype E] {J D : Type*} [Fintype J] {L : ℝ}
    {M : D → Finset (Sym2 V)}
    (h : ∀ v, hub v → ∑ e ∈ F ∪ R, contribution g c v e (s e) = 0)
    (z : V → (from_signs g c (F ∪ R) s hub h).Choice)

omit [Fintype E] in
private theorem ordinary_ends (T : Finset (Link h)) (e : E)
    (i : Link h) (hi : i ∈ piece (incidence h z).adj T e \ fragile h z L r a T) (b : Bool) :
    (incidence h z).adj i b ∈ ordinary g R r := by
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have ht := (mem_filter.mp hi).1
  have hu : (port h z i b).1 ∉ F ∪ exceptional g R r := fun hz ↦
    hn (mem_union_right _ (mem_filter.mpr ⟨ht,b,hz⟩))
  exact mem_sdiff.mpr ⟨(mem_union.mp (port_mem h z i b)).resolve_left
    (fun hh ↦ hu (mem_union_left _ hh)),fun hh ↦ hu (mem_union_right _ hh)⟩

private theorem half_budget (w : ℝ) (hw : 0 ≤ w) (hm : 2 ≤ m) :
    ⌈w / (↑(m/2 : ℕ) : ℝ)⌉₊ ≤ 3 * ⌈w / m⌉₊ := by
  have hl : (0 : ℝ) < ↑(m/2 : ℕ) := by exact_mod_cast (show 0 < m/2 by omega)
  have hu : (m : ℝ) ≤ 3 * ↑(m/2 : ℕ) := by exact_mod_cast (show m ≤ 3 * (m/2) by omega)
  have ht : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  apply Nat.ceil_le.mpr
  push_cast
  apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num : (0:ℝ) ≤ 3))
  rw [← mul_div_assoc,div_le_div_iff₀ hl ht]
  linarith only [mul_le_mul_of_nonneg_right hu hw]

theorem half_fee {u' : ℝ} (hw : 0 ≤ L) (hu : 0 ≤ u') (hm : 2 ≤ m) (hn : 2 ≤ n) :
    fee k (m/2) (n/2) u' L ≤ 3 * fee k m n u' L := by
  unfold fee
  rw [mul_add]
  exact Nat.add_le_add (half_budget _ (by positivity) hm) (half_budget _ (by positivity) hn)

set_option maxHeartbeats 600000 in
theorem full_fragments (hd : Transfer.Large K d) (hb : b = blockSize d 100)
    (hr : r = b^2) (hr' : 2 ≤ r)
    (ha : ∀ v, ((F ∪ exceptional g R r).filter fun e ↦ g e (a e) = v).card ≤ 2)
    (P : V → J) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hk : ∀ j, (hubs hub P j).card ≤ k)
    (hu : ∀ v, hub v → (degree g (F ∪ R) v : ℝ) ≤ 2*w (P v))
    (hN : 3*d^3+1 < N)
    (hx : ∀ q : Sequence (graph g (ordinary g R r)),
      Danger (largeHub g (F ∪ R) hub (hubThreshold d)) M b N q →
        ¬q.passage (continuation g R hr' (from_signs g c (F ∪ R) s hub h)) z) :
    ∃ B : Finset (Link h),
      (∀ j, (B.filter fun i ↦ P i.1 = j).card ≤
        fee k (d^3/2) (blockSize d 50/2) (w j) (hubThreshold d)) ∧
      let T := univ \ B
      let p := (incidence h z).adj
      let A := restrictedLinks h z (hubThreshold d) (F ∪ exceptional g R r) a
      ∀ e ∈ F ∪ R,
        let Y := zone p T e
        Y.card ≤ 3*d^3+1 ∧
        ((piece p T e ∩ A).card : ℝ) ≤ 140 * L2 d ^ 50 ∧
        ((Y \ ordinary g R r).card : ℝ) ≤ 140 * L2 d ^ 50 ∧
        (∃ n : ℕ, (n : ℝ) ≤ 140 * L2 d ^ 50 ∧
          PathPieces (graph g (ordinary g R r)) (Y ∩ ordinary g R r) (endpoints g)
            (continuation g R hr' (from_signs g c (F ∪ R) s hub h)) z
            (largeHub g (F ∪ R) hub (hubThreshold d)) N n) ∧
        (∀ v, (degree g Y v : ℝ) ≤ L2 d ^ 600) ∧ (leaves g Y hub).card ≤ 2 := by
  let n := blockSize d 50
  have hn : 1000 ≤ n := (length_estimates hd (by decide : 1 ≤ 50)).2.2
  have hm : 1000 ≤ d := by
    exact (length_estimates hd (by decide : 1 ≤ 50)).2.2.trans (blockSize_degree hd (by decide))
  have hm' := Nat.pow_le_pow_left hm 3
  have hrb : 10*b ≤ r := by
    rw [hr,sq]
    apply Nat.mul_le_mul_right
    rw [hb]
    exact (show 10 ≤ 1000 by decide).trans (length_estimates hd (by decide : 1 ≤ 100)).2.2
  obtain ⟨B,hB,ht⟩ := cut_links h z P w hw k (threshold hd).1 ha hk hu
    (by omega : 0 < d^3/2) (by omega : 0 < n/2)
  refine ⟨B,hB,?_⟩
  let T := univ \ B
  let p := incidence h z
  let A := restrictedLinks h z (hubThreshold d) (F ∪ exceptional g R r) a
  intro T' p' A' e he Y
  obtain ⟨hs,hi,hx'⟩ := ht e
  have hy : Y.card ≤ 3*d^3+1 := hs.trans (by omega)
  have hc : (piece p.adj T e ∩ A).card ≤ 6*n := hi.trans (by omega)
  have he' : (Y ∩ (F ∪ exceptional g R r)).card ≤ 2+12*n := hx'.trans (by omega)
  have ho : (Y \ ordinary g R r).card ≤ 2+12*n := zone_other h z T he he'
  have hu' := p.bad_bound _ _ _ e hc he'
  have hg : Girth (graph g (ordinary g R r)) (10*b) :=
    fun v q hq ↦ hrb.trans_lt (girth g R r v q hq)
  have paths := path_pieces hg (pair_proper hr' _ z) hx
    (aligned h z (hubThreshold d) hr' a T e) (by omega) (hy.trans_lt hN)
    (fun _ ↦ ordinary_edge hr') (ordinary_ends h z T e) hu'
  have bound {c : ℕ} (h : c ≤ 2*(4+30*n)+1) : (c : ℝ) ≤ 140*L2 d^50 := by
    have hh : (c : ℝ) ≤ 70 * blockSize d 50 := by
      exact_mod_cast h.trans (links_size hd).2.1
    linarith only [hh,blockSize_high hd 50]
  refine ⟨hy,bound (hc.trans (by omega)),bound (ho.trans (by omega)),
    ⟨_,bound le_rfl,paths⟩,fun v ↦ ?_,zone_leaves h z T e⟩
  have hh : degree g Y v ≤ 2*(2*r+2+12*n + (2*(4+30*n)+1)*2) :=
    (paths.degree_le hr' v).trans (Nat.mul_le_mul_left _
      (Nat.add_le_add (ho.trans (by omega)) le_rfl))
  rw [hr,hb] at hh
  have hu := Nat.cast_le (α := ℝ) |>.mpr hh
  push_cast at hu
  exact hu.trans (links_tag hd)

end LinearArboricity.Terminal.Links
