import LinearArboricity.PaymentOutside

/-! The other bit of the nonkernel category records the forward
edges. Unlike the blocked-neighbor flag, this flag never changes. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Coarse
open Splitting Potential Scale

universe u

variable {V : Type u} [Fintype V] {d k r l u : ℕ} {m α : ℝ} {M G H L W : SimpleGraph V}
    {X U Z : Finset V} {P : Finset (SimpleGraph V)} {o : V → V → Bool}
    {T E Y S : Finset (Sym2 V)} {rank : V → ℕ} {a : V → V → ℕ}
    {x y : V} {i j b : Bool} {e : Sym2 V}

lemma category_forward (h : Body.Bundle W d P H) (ht : T ⊆ edgeList W)
    (ho : DirectedSet T o) :
    e ∈ category T E o (tagCat P (flags rank) X) x i (.inr (true,b)) ↔
      ∃ y, (portion H (T \ E)).Adj x y ∧ rank x < rank y ∧ o x y = i ∧
        decide (y ∈ X) = b ∧ s(x,y) = e := by
  constructor
  · intro hm
    obtain ⟨hw,hn,hc⟩ := in_category.mp hm
    obtain ⟨he,hx⟩ := mem_occupied.mp hw
    have hh := extremity_edge o i e
    have hy := ho.oriented he i
    rw [hx] at hh hy
    have ha : W.Adj x (extremity o (!i) e) := mem_list.mp (ht (hh.symm ▸ he))
    unfold tagCat at hc
    split_ifs at hc with hd
    simp only [flags, Sum.inr.injEq, Prod.mk.injEq, decide_eq_true_eq] at hc
    have hg : H.Adj x (extremity o (!i) e) := by
      rw [h.cover] at ha
      exact Or.resolve_right ha (fun h => hd h)
    exact ⟨_,⟨hg, hh.symm ▸ mem_sdiff.mpr ⟨he,hn⟩⟩,hc.1,hy,hc.2,hh⟩
  · rintro ⟨y,ha,hy,hi,hb,rfl⟩
    obtain ⟨he,hn⟩ := mem_sdiff.mp ha.2
    obtain ⟨hx,hh⟩ := ho.at_end he hi
    refine in_category.mpr ⟨mem_occupied.mpr ⟨he,hx⟩,hn,?_⟩
    have hd : ¬∃ J ∈ P, J.Adj x y := by
      rintro ⟨J,hj,hJ⟩
      exact h.apart J hj _ _ ha.1 hJ
    rw [hh,tagCat,dif_neg hd,flags,decide_eq_true hy,hb]

lemma ahead_card (h : Body.Bundle W d P H) (ht : T ⊆ edgeList W) (ho : DirectedSet T o)
    (E : Finset (Sym2 V)) (rank : V → ℕ) (X : Finset V) (x : V) (i b : Bool) :
    (category T E o (tagCat P (flags rank) X) x i (.inr (true,b))).card =
    (Balance.piece (Balance.piece (ahead (portion H (T \ E)) univ rank x) (o x) i)
      (fun y => decide (y ∈ X)) b).card := by
  let S := Balance.piece (Balance.piece (ahead (portion H (T \ E)) univ rank x)
    (o x) i) (fun y => decide (y ∈ X)) b
  have he : category T E o (tagCat P (flags rank) X) x i (.inr (true,b)) =
      S.image (fun y => s(x,y)) := by
    ext e
    rw [category_forward h ht ho]
    simp [S,Balance.piece,ahead,and_assoc]
  rw [he,card_image_of_injective]
  intro y z hyz
  rcases Sym2.eq_iff.mp hyz with h'|h'
  · exact h'.2
  · exact h'.2.trans h'.1

lemma ahead_sum (h : Body.Bundle W d P H) (ht : T ⊆ edgeList W) (ho : DirectedSet T o)
    (E : Finset (Sym2 V)) (rank : V → ℕ) (X : Finset V) (x : V) :
    (∑ i : Bool, ∑ b : Bool, ((category T E o (tagCat P (flags rank) X)
      x i (.inr (true,b))).card:ℝ)) = (ahead (portion H (T \ E)) univ rank x).card := by
  simp only [Fintype.sum_bool,ahead_card h ht ho, ← Nat.cast_add]
  rw [Nat.add_comm (Balance.piece _ _ true).card,
      Nat.add_comm (Balance.piece _ _ true).card, Balance.piece_count, Balance.piece_count,
      Nat.add_comm,Balance.piece_count]

lemma ahead_step (h : Body.Bundle W d P H) (ht : T ⊆ edgeList W) (ho : DirectedSet T o)
    (ha : Allocated T E S o (tagCat P (flags rank) X) α Y j l) (x : V) :
    ((ahead (portion H (Y \ (Y ∩ E))) univ rank x).card:ℝ) ≤
      share α j * (ahead (portion H (T \ E)) univ rank x).card + 4 := by
  have hh : Y \ (Y ∩ E) = Y \ E := by ext; simp
  have hs : Y ⊆ T := ha.subset.trans sdiff_subset
  rw [hh, ← ahead_sum h (hs.trans ht) (ho.sub hs) E rank X x,
      ← ahead_sum h ht ho E rank X x, mul_sum]
  have he := sum_le_sum (s := (univ : Finset Bool)) (fun i _ =>
    sum_le_sum (s := (univ : Finset Bool)) (fun b _ =>
      (sub_lt_iff_lt_add'.mp (abs_lt.mp (ha.other x i (.inr (true,b)))).2).le))
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_ofNat, ← mul_sum] at he ⊢
  linarith only [he]

end LinearArboricity.Payment.Coarse
