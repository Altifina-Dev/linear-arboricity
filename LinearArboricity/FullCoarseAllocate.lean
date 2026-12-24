import LinearArboricity.FullPrimeSeats
import LinearArboricity.CoarseSplit

/-! Simultaneous division of sockets and the undivided virtual edges
in a coarse group. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Sockets
open Balance Potential Splitting Payment.Prime.Marked

universe u v
variable {V : Type u} [Fintype V] {C : Type v} [Fintype C]
    {G H : SimpleGraph V} {U X : Finset V} {o : V → V → Bool}
    {T E Y M : Finset (Sym2 V)} {c : V → V → C} {e : Sym2 V}
    {i j : Bool} {x y : V} {k d K : ℕ}

variable {b : Sym2 V → Bool} {α : ℝ} {f : Sym2 V → ℝ} {p : C}

variable {σ : Spec V} {S : Bag V} {z u₀ : Dir V}

theorem allocate (hf : Flow E M o α f) (c : V → V → C)
    (hs : E ⊆ T) (hm : ∀ e ∈ T, e ∈ M → e ∈ E)
    (hq : Seats σ S u₀ T o k) (ha : 0 ≤ α ∧ α ≤ 1) {cost : Bool → ℕ}
    (hl : ∀ j, (cost j : ℝ) = share α j * k) :
    ∃ b z, Decides (T \ M) f b ∧ Evenly σ S u₀ α z ∧ ∀ j,
      Seats σ (piece S z j) u₀ (piece (T \ M) b j) o (cost j) ∧
      Allocated T E M o c α (piece (T \ M) b j) j (cost j) := by
  obtain ⟨b,z,hb,hz,hc,hw⟩ :=
    Sockets.split σ S u₀ (T \ M) (code E o c) Prod.fst (fun e _ => hf.range e) ha
  have main (x i) : Fair (occupied E o x i \ M) f b := by
    rw [← code_main (c := c) hs]
    exact hc i _
  have aux (x i p) : Fair (category T E o c x i p) f b := by
    rw [← code_other hm]
    exact hc i _
  refine ⟨b,z,hb,hz,fun j => ?_⟩
  have room : Seats σ (piece S z j) u₀ (piece (T \ M) b j) o (cost j) := by
    intro x i
    rw [atRow_piece,occupied,piece_fiber]
    have hh := hw i x j (cost j)
    rw [code_vertex,← occupied_sdiff] at hh
    apply hh
    rw [hl,occupied_sdiff]
    obtain ⟨t,ht,ht'⟩ := hf.totals x i
    have bound : Balance.target (occupied T o x i \ M) f j ≤ share α j * (occupied T o x i).card := by
      refine target_capacity (X := occupied E o x i) (occupied_sub hs) ht ha ?_ ht' j
      intro e he hm
      exact hf.other _ (fun hE => hm (mem_occupied.mpr ⟨hE,(mem_occupied.mp he).2⟩))
    apply le_trans (add_le_add_right bound _)
    rw [← mul_add,← Nat.cast_add]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hq x i)) (share_pos ha j)
  refine ⟨room,filter_subset _ _,room.quota,?_,?_⟩
  · intro x i
    obtain ⟨t,ht,ht'⟩ := hf.totals x i
    rw [piece_main hs]
    exact (main x i).accuracy ht (Nat.cast_le.mpr (card_le_card sdiff_subset)) ht' j
  · intro x i p
    have hh := aux x i p j
    have hx : ∀ e ∈ category T E o c x i p, f e = α :=
      fun e he => hf.other e (mem_filter.mp he).2.1
    rw [target_const hx] at hh
    rwa [piece_other hm]

end LinearArboricity.Sockets
