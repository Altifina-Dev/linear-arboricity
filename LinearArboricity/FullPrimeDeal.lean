import LinearArboricity.FullPrimeSlack

/-! The first prescribed split separates the classes. The same
vertex count simultaneously includes all real and marked positions. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime.Marked

open Splitting Separation Signs Sockets

universe u

variable {V : Type u} [Fintype V] {k : ℕ} {G F H : SimpleGraph V}
    {X W Z : Finset V} {R C : V → Finset V} {f : V → Fin 3} {i : Fin 3}
    {σ : Spec V} {S : Bag V}

lemma count_bin {f : RealEdge H → Bool} {b : Sym2 V → Bool}
    (hb : ∀ e : RealEdge H, b e.val = f e) (j : Bool) (x : V) (i : Bool)
    :
    (Balance.piece ((piece H b j).neighborFinset x) (flagAt R x) i).card ≤
      ∑ e, if f e = j then inc (points H R) e (x,i) else 0 := by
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
  refine hc.trans ?_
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

lemma deal (h : Request H R k) (hd : ∀ v, H.degree v + (row σ S v).card ≤ 2*k)
    (hh : Small σ S 2) (hs : OpenSets σ S H R k) :
    ∃ (B : Bool → SimpleGraph V) (z : Dir V),
      (∀ e, Payment.count H e = Payment.count (B false) e + Payment.count (B true) e) ∧
      ∀ j, B j ≤ H ∧ (∀ v, (B j).degree v + (row σ (Balance.piece S z j) v).card ≤ k) ∧
        Separate σ (Balance.piece S z j) ∧ ∀ x, ((B j).neighborFinset x ∩ R x).card ≤ 1 := by
  obtain ⟨f,hf⟩ := Slack.divide (fits h hd hh) (slack h hd hs)
  let b := fun e => if he : e ∈ H.edgeFinset then f (.inl ⟨e,he⟩) else false
  let z := fun e => if he : e ∈ S then f (.inr ⟨e,he⟩) else false
  have hb (e : RealEdge H) : b e.val = f (.inl e) := by simp only [b,dif_pos e.property]
  have hz (e : ↥S) : z e.val = f (.inr e) := by simp only [z,dif_pos e.property]
  refine ⟨piece H b,z,piece_count H b,fun j => ?_⟩
  have hb' (x : V) (i : Bool) :
      ∑ e, (if f (.inl e) = j then inc (ends σ S H R) (.inl e) (.inl (x,i)) else 0) =
      ∑ e, (if f (.inl e) = j then inc (points H R) e (x,i) else 0) := by
    refine sum_congr rfl fun e _ => ?_
    simp [inc,ends]
    split_ifs <;> rfl
  have ht (x : V) : (Balance.piece ((piece H b j).neighborFinset x) (flagAt R x) true).card ≤
      budget R k (x,true) := by
    have hu := hf (.inl (x,true)) j
    rw [Fintype.sum_sum_type,hb'] at hu
    exact (count_bin hb j x true).trans ((Nat.le_add_right _ _).trans hu)
  refine ⟨?_,?_,?_,?_⟩
  · intro x y he
    have hx : s(x,y) ∈ (piece H b j).edgeFinset := mem_edgeFinset.mpr he
    rw [piece_set] at hx
    exact mem_edgeFinset.mp (mem_filter.mp hx).1
  · intro x
    have hu := hf (.inl (x,false)) j
    rw [Fintype.sum_sum_type,hb'] at hu
    have hr : (row σ (Balance.piece S z j) x).card =
        ∑ e, if f (.inr e) = j then inc (ends σ S H R) (.inr e) (.inl (x,false)) else 0 := by
      rw [row,Balance.piece,filter_filter,card_filter,← sum_attach S]
      change (∑ e : ↥S, if z e.val = j ∧ σ.site e.val = x then 1 else 0) = _
      refine sum_congr rfl fun e _ => ?_
      by_cases h : f (.inr e) = j <;> simp [inc,ends,hz,h]
    rw [← hr] at hu
    have hc := (Nat.add_le_add_right (count_bin hb j x false) _).trans hu
    have ha := ht x
    have hw := Balance.piece_count ((piece H b j).neighborFinset x) (flagAt R x)
    rw [card_neighborFinset_eq_degree] at hw
    simp only [limit,budget,Bool.false_eq_true,↓reduceIte] at hc ha
    have hm : (R x).card ≤ H.degree x := card_le_card (h.sub x)
    have := hd x
    omega
  · intro c
    have hu := hf (.inr c) j
    rw [Fintype.sum_sum_type] at hu
    refine le_trans ?_ ((Nat.le_add_left _ _).trans hu)
    rw [col,Balance.piece,filter_filter,card_filter,← sum_attach S]
    change (∑ e : ↥S, if z e.val = j ∧ σ.cls e.val = c then 1 else 0) ≤ _
    refine sum_le_sum fun e _ => ?_
    by_cases h : f (.inr e) = j <;> simp [inc,ends,hz,h]
  · intro x
    have hu := ht x
    have he : Balance.piece ((piece H b j).neighborFinset x) (flagAt R x) true =
        (piece H b j).neighborFinset x ∩ R x := by ext; simp [Balance.piece,flagAt]
    rw [he] at hu
    simp only [budget,↓reduceIte] at hu
    have := h.size x
    omega

end LinearArboricity.Payment.Prime.Marked
