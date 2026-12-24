import LinearArboricity.PrimePrescribe

/-! Translate the signs of both bins back into a pair of graphs.
Only the surviving pairs require an extra bin. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Splitting Separation Signs

universe u

variable {V : Type u} [Fintype V] {k : ℕ} {G F H : SimpleGraph V}
    {X : Finset V} {R : V → Finset V}

lemma directed_bin {f : RealEdge H → Bool} {b : Sym2 V → Bool}
    (hb : ∀ e : RealEdge H, b e.val = f e) (j : Bool) (x : V) (i : Bool)
    (ht : ∑ e, (if f e = j then inc (points H R) e (x,i) else 0) ≤ budget R k (x,i)) :
    (Balance.piece ((piece H b j).neighborFinset x) (flagAt R x) i).card ≤ budget R k (x,i) := by
  let W := Balance.piece ((piece H b j).neighborFinset x) (flagAt R x) i
  let S := univ.filter (fun e : RealEdge H => f e = j ∧ ∃ c, points H R e c = (x,i))
  have hs : W.image (fun y => s(x,y)) ⊆ S.image Subtype.val := by
    intro e he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    obtain ⟨hy,hi⟩ := mem_filter.mp hy
    have hh : s(x,y) ∈ (piece H b j).edgeFinset :=
      mem_edgeFinset.mpr ((mem_neighborFinset _ _ _).mp hy)
    rw [piece_set] at hh
    obtain ⟨he,hj⟩ := mem_filter.mp hh
    let z : RealEdge H := ⟨s(x,y),he⟩
    refine mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,(hb z).symm.trans hj,?_⟩,rfl⟩
    exact (ends_kind z x (flagAt R) i).mpr ⟨y,mem_edgeFinset.mp he,hi,rfl⟩
  have hc : W.card ≤ S.card := by
    have hh := (card_le_card hs).trans card_image_le
    rw [card_image_of_injective] at hh
    · exact hh
    intro y z hyz
    rcases Sym2.eq_iff.mp hyz with h|h
    · exact h.2
    · exact h.2.trans h.1
  refine hc.trans (le_trans ?_ ht)
  unfold S
  rw [card_filter]
  apply sum_le_sum
  intro e _
  split
  · rename_i h
    obtain ⟨he,c,hc⟩ := h
    rw [if_pos he]
    cases c <;> simp [inc,hc]
  · exact Nat.zero_le _

lemma deal (h : Request H R k) (hd : ∀ v, H.degree v ≤ 2*k) (hs : OpenSets H R k) :
    ∃ B : Bool → SimpleGraph V,
      (∀ e, Payment.count H e = Payment.count (B false) e + Payment.count (B true) e) ∧
      ∀ j, B j ≤ H ∧ (∀ v, (B j).degree v ≤ k) ∧
        ∀ x, ((B j).neighborFinset x ∩ R x).card ≤ 1 := by
  obtain ⟨f,hf⟩ := Slack.divide (fits_budget h hd) (slack h hd hs)
  let b := fun e => if he : e ∈ H.edgeFinset then f ⟨e,he⟩ else false
  have hb (e : RealEdge H) : b e.val = f e := by simp only [b,dif_pos e.property]
  refine ⟨piece H b,piece_count H b,fun j => ⟨?_,?_,?_⟩⟩
  · intro x y he
    have hh : s(x,y) ∈ (piece H b j).edgeFinset := mem_edgeFinset.mpr he
    rw [piece_set] at hh
    exact mem_edgeFinset.mp (mem_filter.mp hh).1
  · intro x
    have hh := add_le_add (directed_bin hb j x false (hf _ j))
      (directed_bin hb j x true (hf _ j))
    rw [Balance.piece_count] at hh
    simp only [budget,Bool.false_eq_true,↓reduceIte] at hh
    rw [card_neighborFinset_eq_degree] at hh
    have hu : (R x).card ≤ H.degree x := card_le_card (h.sub x)
    have := hd x
    omega
  · intro x
    have hh := directed_bin hb j x true (hf _ j)
    have he : Balance.piece ((piece H b j).neighborFinset x) (flagAt R x) true =
        (piece H b j).neighborFinset x ∩ R x := by ext; simp [Balance.piece,flagAt]
    rw [he] at hh
    simp only [budget,↓reduceIte] at hh
    have := h.size x
    omega

end LinearArboricity.Payment.Prime
