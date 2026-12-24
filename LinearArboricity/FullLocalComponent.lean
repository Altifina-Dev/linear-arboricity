import LinearArboricity.FullPrimeSealed
import LinearArboricity.TurnComponent
import LinearArboricity.HeavyComponent

/-! Claim on a closed incidence component in §9.2.4.
Real edges are counted only after excluding every edge with a
prescribed position. In the case with hubs, inactive tags may lie
outside the component. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity

universe u

variable {V : Type u} [Fintype V] {G H F D : SimpleGraph V} {U X Y W : Finset V}
    {A : Finset (SimpleGraph V)} {d k n g : ℕ} {R : V → Finset V}

namespace Separation

open Body Potential

theorem full_component {T Z : Finset V} {a : ℝ} {r : V → ℕ}
    (hk : Kernel D univ T r a) (hi : ∀ x ∈ T, ∀ y ∈ T, H.Adj x y → F.Adj x y)
    (hc : ∀ v, (critical H F T Z r g v).card ≤ 2)
    (ha : Family G d A) (hd : 10 ≤ (d : ℝ))
    (hn : d ≤ n) (hg : n ≤ 2 ^ (g/2))
    (hl : 1000 ≤ (k : ℝ)) (hu : U.Nonempty) (hb : ∀ x ∈ U, degIn H X x ≤ 10)
    (tags : V → ℕ)
    (hpos : ∀ v ∈ U, 49/100 * (k:ℝ) ≤ ((degIn (Channel.Turn.plain H R) U v + tags v : ℕ):ℝ))
    (hout : (∑ v ∈ univ \ U, (tags v : ℝ)) ≤ total d A)
    (hm : |(∑ v, (tags v : ℝ)/(2*k)) - total d A| ≤ total d A / 1000)
    (he : ∑ v, ((tags v : ℝ)/(2*k) - mass d A v)^2 ≤ total d A / 400) :
    n ≤ (candidates (Channel.Turn.plain H R) U X).card ∨ (d:ℝ)/100 ≤ total d A := by
  have hp : (0 : ℝ) < k := by linarith
  have hW : 0 ≤ total d A := by linarith only [(abs_nonneg _).trans hm]
  refine component (H := Channel.Turn.plain H R) hk (fun x hx y hy h ↦ hi x hx y hy h.1)
    (fun v ↦ (card_le_card (critical_mono (Channel.Turn.plain_le H R) v)).trans (hc v))
    ha hd hn hg hl hu ?_ (fun v ↦ (tags v : ℝ)/(2*k)) ?_ ?_ he
  · intro x hx
    apply le_trans _ (hb x hx)
    apply card_le_card
    intro y hy
    exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr
      ((mem_neighborFinset _ _ _).mp (mem_inter.mp hy).1).1,(mem_inter.mp hy).2⟩
  · have hh := sum_le_sum hpos
    rw [sum_const,nsmul_eq_mul] at hh
    simp only [Nat.cast_add,sum_add_distrib] at hh
    have hz := sum_le_sum_of_subset_of_nonneg (f := fun v ↦ (tags v:ℝ))
      (subset_univ U) (fun _ _ _ ↦ Nat.cast_nonneg _)
    have hsum : ∑ v, (tags v:ℝ)/(2*k) ≤ (201/200)*total d A := by
      linarith only [(abs_le.mp hm).2,hW]
    rw [← Body.sum_div,div_le_iff₀ (by positivity)] at hsum
    rw [Nat.cast_sum]
    linarith only [hh,hz,hsum]
  · have hsmall : (∑ v ∈ univ \ U, (tags v:ℝ)/(2*k)) ≤ total d A / 1000 := by
      rw [← Body.sum_div,div_le_iff₀ (by positivity)]
      linarith only [hout,hW,mul_le_mul_of_nonneg_left hl hW]
    have hsum := (abs_le.mp hm).1
    rw [← sum_sdiff (subset_univ U)] at hsum
    linarith only [hsum,hsmall,hW]

end Separation

namespace Payment.Prime.Marked

open Separation Terminal Potential Sockets Channel.Turn

theorem Tight.many_plain {σ : Spec V} {S : Bag V} {p r : ℕ}
    (h : Tight σ S H R k W) (hp : Transfer.Large r p)
    (hS : Small σ S 2) (hr : Request H R k) (hk : 100 ≤ k)
    (hs : H ≤ D)
    (hc : ∀ x, (Separation.critical H D univ X (fun _ ↦ 0) (Free.girth p) x).card ≤ 2)
    (hb : ∀ x, degIn H Y x ≤ 10) :
    (p^Transfer.r0)^12 ≤ (candidates (Channel.Turn.plain H R) W Y).card := by
  have hh (v) (hv : v ∈ W) : 40 ≤ degIn (Channel.Turn.plain H R) W v := by
    have he : H.neighborFinset v ⊆ ((Channel.Turn.plain H R).neighborFinset v ∩ W) ∪ attached R v := by
      intro y hy
      by_cases ha : y ∈ attached R v
      · exact mem_union_right _ ha
      have hxy := (mem_neighborFinset _ _ _).mp hy
      have he : (Channel.Turn.plain H R).Adj v y := ⟨hxy,by simpa [attached] using ha⟩
      exact mem_union_left _ (mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr he,
        h.closed v hv y hxy ha⟩)
    have ht : 2*k ≤ degIn (Channel.Turn.plain H R) W v + (attached R v).card + 2 :=
      (h.full _ hv).ge.trans (Nat.add_le_add ((card_le_card he).trans (card_union_le _ _))
        (by exact_mod_cast hS.site v))
    apply Nat.cast_le (α := ℝ) |>.mp
    have hu := (Nat.cast_le (α := ℝ)).mpr ht
    have hx := (Nat.cast_le (α := ℝ)).mpr hk
    push_cast at hu hx ⊢
    linarith only [hr.load v,hu,hx]
  have hw : 40 * W.card ≤ ∑ v ∈ W, degIn (Channel.Turn.plain H R) W v := by
    simpa only [sum_const,smul_eq_mul,mul_comm] using sum_le_sum hh
  have hW : (p^Transfer.r0)^12 ≤ W.card := by
    by_contra! hsmall
    have ht := sparse_positions (full_kernel D) (G := Channel.Turn.plain H R) (fun _ _ _ _ ha ↦ hs ha.1)
      (fun x ↦ (card_le_card (critical_mono (Channel.Turn.plain_le H R) x)).trans (hc x))
      (Nat.mul_div_le (Free.girth p) 2) (hsmall.trans_le (large_window hp))
    have := card_pos.mpr h.inhabited
    omega
  have he : ∑ v ∈ W, degIn (Channel.Turn.plain H R) Y v ≤ 10*W.card := by
    refine le_trans (sum_le_sum (g := fun _ ↦ 10) ?_) (by rw [sum_const,smul_eq_mul,mul_comm])
    intro v _
    apply le_trans _ (hb v)
    apply card_le_card
    intro y hy
    exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr
      ((mem_neighborFinset _ _ _).mp (mem_inter.mp hy).1).1,(mem_inter.mp hy).2⟩
  have := clean_count (Channel.Turn.plain H R) W Y
  omega

end Payment.Prime.Marked
end LinearArboricity
