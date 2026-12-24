import LinearArboricity.FullWireRead

/-! Wiring for the first prescribed round and its two child assignments. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Sockets
open Channel Channel.Turn

universe u

variable {V J I U : Type u} [Fintype V] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {k : ℕ}
    {σ : Spec V} {S : I → Bag V}

theorem Placement.demand (p : Placement σ S l H k) (f : Dart I V U J k → Bool)
    (i : I) (x : V) (b : Bool) :
    (row σ (Balance.piece (S i) (p.paint f i) b) x).card ≤
      ((holes l H k i x).filter (fun t => f (vacancy k i x t) = b)).card := by
  let T := (holes l H k i x).filter (fun t => f (vacancy k i x t) = b)
  rw [← card_image_of_injective T Fin.val_injective]
  refine card_le_card_of_injOn (p.index i) ?_ ?_
  · intro e he
    obtain ⟨he,hx⟩ := mem_filter.mp he
    obtain ⟨he,hb⟩ := mem_filter.mp he
    refine mem_image.mpr ⟨p.slot he,?_,rfl⟩
    change p.slot he ∈ (holes l H k i x).filter (fun t => f (vacancy k i x t) = b)
    rw [← hx]
    exact mem_filter.mpr ⟨p.valid_slot he,(p.paint_eq f he).symm.trans hb⟩
  · intro d hd e he hh
    obtain ⟨hd,hx⟩ := mem_filter.mp hd
    obtain ⟨he,hy⟩ := mem_filter.mp he
    exact p.inj i _ _ (mem_filter.mp hd).1 (mem_filter.mp he).1 (hx.trans hy.symm) hh

/-- All ties are fixed before the signs are chosen. The simultaneous
degree and separation conclusions hold for every balanced signing. -/
theorem connect (hc : ∀ i j e, e ∈ S i → e ∉ (H j).edgeSet)
    (hr : ∀ i x, (row σ (S i) x).card ≤ 2)
    (hd : ∀ i c, (col σ (S i) c).card ≤ 2)
    (hf : ∀ i x, (row σ (S i) x).card ≤ gaps l H k i x) :
    ∃ g : Wiring I V k, Bonds g l H ∧ ∀ f : Dart I V U J k → Bool,
      (∀ i e, ∑ a ∈ tied g l H i e, Signs.value (f a) = 0) →
      ∃ p : I → Dir V, (∀ i b, Separate σ (Balance.piece (S i) (p i) b)) ∧
        ∀ i x b, (row σ (Balance.piece (S i) (p i) b) x).card ≤
          ((holes l H k i x).filter (fun t => f (vacancy k i x t) = b)).card := by
  obtain ⟨p⟩ := place hr hf
  exact ⟨p.wire,p.bonds hc,fun f hz => ⟨p.paint f,p.separate f hd hz,p.demand f⟩⟩

end LinearArboricity.Sockets
