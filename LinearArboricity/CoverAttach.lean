import LinearArboricity.CoverPool
import LinearArboricity.Many

/-! Give each missed vertex a neighbor on a different matching edge. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cover

universe u

variable {V : Type u} [Fintype V] {d : ℕ} {G M : SimpleGraph V}
  {A : Finset (Finset V)} {Z : Finset V}

structure Attached (G M : SimpleGraph V) (Z : Finset V) (T : Finset (V × V)) : Prop where
  edge : ∀ a ∈ T, a.1 ∈ missed M ∧ G.Adj a.1 a.2 ∧ a.2 ∈ Z ∧ a.2 ∉ missed M
  once : ∀ x ∈ missed M, ∃! a, a ∈ T ∧ a.1 = x
  distinct : (T : Set (V × V)).Pairwise fun a b => Cycles.key M a.2 ≠ Cycles.key M b.2

private noncomputable def options (G M : SimpleGraph V) (Z : Finset V) :=
  univ.filter fun a : V × V =>
    a.1 ∈ missed M ∧ G.Adj a.1 a.2 ∧ a.2 ∈ Z ∧ a.2 ∉ missed M

private lemma enough (hd : Large d) (hreg : G.IsRegularOfDegree d)
    (m : Near G M A d) (p : Pool G M A d Z) {x : V} (hx : x ∈ missed M) :
    16 * ⌊4 * (log d) ^ 4⌋₊ ≤ ((options G M Z).filter fun a => a.1 = x).card := by
  let X := (G.neighborFinset x ∩ Z) \ (G.neighborFinset x ∩ missed M)
  have he : X.card ≤ ((options G M Z).filter fun a => a.1 = x).card := by
    refine card_le_card_of_injOn (Prod.mk x) ?_ (fun _ _ _ _ h => (Prod.mk.inj h).2)
    intro y hy
    obtain ⟨hy', hn⟩ := mem_sdiff.mp hy
    obtain ⟨hg, hz⟩ := mem_inter.mp hy'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx, (G.mem_neighborFinset x y).mp hg, hz,
      fun h => hn (mem_inter.mpr ⟨hg,h⟩)⟩, rfl⟩
  have hh : ((G.neighborFinset x ∩ Z).card : ℝ) ≤
      X.card + ((G.neighborFinset x ∩ missed M).card : ℝ) := by
    exact_mod_cast card_le_card_sdiff_add_card
  have hl := Nat.floor_le (show 0 ≤ 4 * (log d)^4 by positivity)
  refine le_trans ?_ he
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hl, hh, hd.power.2.1, p.supply x, m.neighbors hd hreg x,
    (show (0 : ℝ) ≤ (log d)^4 by positivity)]

private lemma collision (hd : Large d) (hreg : G.IsRegularOfDegree d)
    (m : Near G M A d) (Z : Finset V) (a : V × V) :
    ((options G M Z).filter fun b => Cycles.key M a.2 = Cycles.key M b.2).card ≤
      ⌊4 * (log d) ^ 4⌋₊ := by
  let X := univ.filter fun y => Cycles.key M y = Cycles.key M a.2
  let E := fun y => G.neighborFinset y ∩ missed M
  have hsub : ((options G M Z).filter fun b => Cycles.key M a.2 = Cycles.key M b.2) ⊆
      X.biUnion (fun y => (E y).image (fun x => (x,y))) := by
    rintro ⟨x,y⟩ h
    obtain ⟨ho, he⟩ := mem_filter.mp h
    obtain ⟨hx, hxy, _⟩ := (mem_filter.mp ho).2
    exact mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, he.symm⟩, mem_image.mpr
      ⟨x, mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxy.symm, hx⟩, rfl⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans (Nat.le_floor ?_))
  rw [Nat.cast_sum]
  have h1 (y) : (((E y).image fun x => (x,y)).card : ℝ) ≤ 2 * (log d)^4 :=
    (Nat.cast_le.mpr card_image_le).trans (m.neighbors hd hreg y)
  refine le_trans (sum_le_sum (s := X) (fun y _ => h1 y)) ?_
  rw [sum_const, nsmul_eq_mul]
  have he : (X.card : ℝ) ≤ 2 := by exact_mod_cast Cycles.fiber_size M (Cycles.key M a.2)
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (log d)^4 by positivity)]

lemma attach (hd : Large d) (hreg : G.IsRegularOfDegree d)
    (m : Near G M A d) (p : Pool G M A d Z) : ∃ T, Attached G M Z T := by
  let k := fun x => if x ∈ missed M then 1 else 0
  let r := ⌊4 * (log d) ^ 4⌋₊
  let conflict := fun a b : V × V => Cycles.key M a.2 = Cycles.key M b.2
  have hr : 1 ≤ r := by
    refine Nat.le_floor ?_
    have hl := hd.log_bound
    have hh := one_le_pow₀ (show 1 ≤ log d by linarith) (n := 4)
    push_cast
    linarith
  have supply (x : V) : k x * (16 * r) ≤ ((options G M Z).filter fun a => a.1 = x).card := by
    by_cases hx : x ∈ missed M
    · rw [show k x = 1 from if_pos hx, one_mul]
      exact enough hd hreg m p hx
    · rw [show k x = 0 from if_neg hx, zero_mul]
      exact Nat.zero_le _
  obtain ⟨T, ht, hc, hp⟩ := Transversal.many (options G M Z) Prod.fst k conflict
    (fun _ _ h => Eq.symm h) (m := 16 * r) (r := r) (by omega) le_rfl supply
    (fun a _ => by
      convert collision hd hreg m Z a using 3)
  refine ⟨T, fun a ha => (mem_filter.mp (ht ha)).2, ?_, hp⟩
  intro x hx
  have he := hc x
  rw [show k x = 1 from if_pos hx] at he
  obtain ⟨a, ha⟩ := card_eq_one.mp he
  have h1 : a ∈ T.filter fun b => b.1 = x := ha.symm ▸ mem_singleton_self _
  refine ⟨a, mem_filter.mp h1, fun b hb => ?_⟩
  exact mem_singleton.mp (ha ▸ mem_filter.mpr hb)

end LinearArboricity.Cover
