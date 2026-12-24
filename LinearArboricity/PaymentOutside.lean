import LinearArboricity.PaymentStart

/-! Blocked neighbors away from the kernel in the actual coarse
groups. The two orientations and the two rank bits give four
categories. In each category the rounding error is less than one. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Coarse
open Splitting Potential Scale

universe u

variable {V : Type u} [Fintype V] {d k r l u : ℕ} {m α : ℝ} {M G H L W : SimpleGraph V}
    {X U Z : Finset V} {P : Finset (SimpleGraph V)} {o : V → V → Bool}
    {T E Y S : Finset (Sym2 V)} {rank : V → ℕ} {a : V → V → ℕ}
    {x y : V} {i j b : Bool} {e : Sym2 V}

lemma category_real (h : Body.Bundle W d P H) (ht : T ⊆ edgeList W)
    (ho : DirectedSet T o) :
    e ∈ category T E o (tagCat P (flags rank) X) x i (.inr (b,true)) ↔
      ∃ y, (portion H (T \ E)).Adj x y ∧ y ∈ X ∧ o x y = i ∧
        decide (rank x < rank y) = b ∧ s(x,y) = e := by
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
    exact ⟨_,⟨hg, hh.symm ▸ mem_sdiff.mpr ⟨he,hn⟩⟩,hc.2,hy,hc.1,hh⟩
  · rintro ⟨y,ha,hy,hi,hb,rfl⟩
    obtain ⟨he,hn⟩ := mem_sdiff.mp ha.2
    obtain ⟨hx,hh⟩ := ho.at_end he hi
    refine in_category.mpr ⟨mem_occupied.mpr ⟨he,hx⟩,hn,?_⟩
    have hd : ¬∃ J ∈ P, J.Adj x y := by
      rintro ⟨J,hj,hJ⟩
      exact h.apart J hj _ _ ha.1 hJ
    rw [hh,tagCat,dif_neg hd,flags,hb,decide_eq_true hy]

lemma outside_card (h : Body.Bundle W d P H) (ht : T ⊆ edgeList W) (ho : DirectedSet T o)
    (E : Finset (Sym2 V)) (rank : V → ℕ) (X : Finset V) (x : V) (i b : Bool) :
    (category T E o (tagCat P (flags rank) X) x i (.inr (b,true))).card =
    (Balance.piece (Balance.piece ((portion H (T \ E)).neighborFinset x ∩ X) (o x) i)
      (fun y => decide (rank x < rank y)) b).card := by
  let S := Balance.piece (Balance.piece ((portion H (T \ E)).neighborFinset x ∩ X)
    (o x) i) (fun y => decide (rank x < rank y)) b
  have he : category T E o (tagCat P (flags rank) X) x i (.inr (b,true)) =
      S.image (fun y => s(x,y)) := by
    ext e
    rw [category_real h ht ho]
    simp [S,Balance.piece,and_assoc]
  rw [he,card_image_of_injective]
  intro y z hyz
  rcases Sym2.eq_iff.mp hyz with h'|h'
  · exact h'.2
  · exact h'.2.trans h'.1

lemma outside_sum (h : Body.Bundle W d P H) (ht : T ⊆ edgeList W) (ho : DirectedSet T o)
    (E : Finset (Sym2 V)) (rank : V → ℕ) (X : Finset V) (x : V) :
    (∑ i : Bool, ∑ b : Bool, ((category T E o (tagCat P (flags rank) X)
      x i (.inr (b,true))).card:ℝ)) = degIn (portion H (T \ E)) X x := by
  simp only [Fintype.sum_bool,outside_card h ht ho, ← Nat.cast_add]
  rw [Nat.add_comm (Balance.piece _ _ true).card,
      Nat.add_comm (Balance.piece _ _ true).card, Balance.piece_count, Balance.piece_count,
      Nat.add_comm,Balance.piece_count]
  rfl

lemma outside_step (h : Body.Bundle W d P H) (ht : T ⊆ edgeList W) (ho : DirectedSet T o)
    (ha : Allocated T E S o (tagCat P (flags rank) X) α Y j l) (x : V) :
    (degIn (portion H (Y \ (Y ∩ E))) X x:ℝ) ≤
      share α j * degIn (portion H (T \ E)) X x + 4 := by
  have hh : Y \ (Y ∩ E) = Y \ E := by ext; simp
  have hs : Y ⊆ T := ha.subset.trans sdiff_subset
  rw [hh, ← outside_sum h (hs.trans ht) (ho.sub hs) E rank X x,
      ← outside_sum h ht ho E rank X x, mul_sum]
  have he := sum_le_sum (s := (univ : Finset Bool)) (fun i _ =>
    sum_le_sum (s := (univ : Finset Bool)) (fun b _ =>
      (sub_lt_iff_lt_add'.mp (abs_lt.mp (ha.other x i (.inr (b,true)))).2).le))
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_ofNat, ← mul_sum] at he ⊢
  linarith only [he]

end LinearArboricity.Payment.Coarse
