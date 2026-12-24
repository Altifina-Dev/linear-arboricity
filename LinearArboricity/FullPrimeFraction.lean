import LinearArboricity.FullPrimeBins
import LinearArboricity.PaymentTwo

/-! Dividing a marked group into two integer costs. The prescribed
socket positions of discarded colors return to the second group. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime.Marked

open Splitting Potential Scale Terminal Sockets

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m n : ℕ}
    {G H L M T U : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η s : ℝ} {o : V → V → Bool}
    {σ : Spec V} {S : Bag V} {w z : Dir V}

open Waiting

variable {E : SimpleGraph V} {t : ℕ} {R : Fin k → Bag V}

omit [Fintype V] in
lemma small_sub {T : Bag V} (hs : T ⊆ S) (h : Small σ S η) : Small σ T η :=
  ⟨fun v => (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))).trans (h.site v),
    fun c => (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))).trans (h.cls c)⟩

lemma fraction (hd : ∀ v, H.degree v + (row σ S v).card ≤ 2*n)
    (hn : 0 < n) (hk : k ≤ n) :
    ∃ (E : SimpleGraph V) (z : Dir V), E ≤ H ∧
      (∀ v, E.degree v + (row σ (Balance.piece S z true) v).card ≤ 2*k) ∧
      ∀ v, (H \ E).degree v + (row σ (Balance.piece S z false) v).card ≤ 2*(n-k) := by
  obtain ⟨o,ho,hq⟩ := orient (H := H) (n := n) (fun v => (Nat.le_add_right _ _).trans (hd v))
  obtain ⟨w,hw⟩ := occupy ho hq hd
  let t : ℝ := (k:ℝ)/n
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have ht : 0 ≤ t ∧ t ≤ 1 :=
    ⟨by unfold t; positivity,(div_le_one hp).mpr (Nat.cast_le.mpr hk)⟩
  obtain ⟨b,z,_,_,hc⟩ := portion ho hw (fun _ => ∅) ht
  have he : (k:ℝ) = share t true * n :=
    (div_mul_cancel₀ _ hp.ne').symm
  have hu : ((n-k:ℕ):ℝ) = share t false * n := by
    rw [Nat.cast_sub hk]
    change (n:ℝ) - k = (1-t)*n
    unfold t
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hp.ne']
  have hs : H \ piece H b true ≤ piece H b false := by
    intro x y he
    have hh := piece_count H b s(x,y)
    have hc : s(x,y) ∈ H.edgeSet := he.1
    have hn' : s(x,y) ∉ (piece H b true).edgeSet := he.2
    rw [count_eq.mpr hc,count_zero.mpr hn',add_zero] at hh
    exact (count_eq (e := s(x,y)) (J := piece H b false)).mp hh.symm
  refine ⟨piece H b true,z,(hc true).1,((hc true).2.2 k he).degree (hc true).2.1,fun v => ?_⟩
  exact (Nat.add_le_add_right (degree_le_of_le hs) _).trans
    (((hc false).2.2 (n-k) hu).degree (hc false).2.1 v)

noncomputable def second (S : Bag V) (z : Dir V)
    (R : Fin k → Bag V) (e : Fin t ⊕ Fin l ≃ Fin k) :=
  Balance.piece S z false ∪ univ.biUnion (fun j => R (e (.inr j)))

omit [Fintype V] in
lemma second_sub (hR : Distribution (Balance.piece S z true) R) (e : Fin t ⊕ Fin l ≃ Fin k) :
    second S z R e ⊆ S := by
  intro x hx
  rcases mem_union.mp hx with h|h
  · exact (mem_filter.mp h).1
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
  exact (mem_filter.mp (hR.sub _ hj)).1

omit [Fintype I] in
lemma second_space (c : Output G E L M X A μ N p k K) (e : Fin t ⊕ Fin l ≃ Fin k)
    (hR : Sockets.Painted σ (Balance.piece S z true) c.F R)
    (h : ∀ v, (H \ E).degree v + (row σ (Balance.piece S z false) v).card ≤ 2*(n-k))
    (ht : n-k+l = 2*k) (v : V) :
    (c.second e H).degree v + (row σ (second S z R e) v).card ≤ 2*(2*k) := by
  have hs : (c.second e H).degree v ≤ (H \ E).degree v + (joined (c.discarded e) univ).degree v := by
    unfold Output.second
    convert Output.combine (H \ E) (joined (c.discarded e) univ) v using 1 <;> congr 2 <;>
      exact Subsingleton.elim _ _
  have hr : (row σ (second S z R e) v).card ≤ (row σ (Balance.piece S z false) v).card +
      ∑ j, (row σ (R (e (.inr j))) v).card := by
    have hh : row σ (second S z R e) v = row σ (Balance.piece S z false) v ∪
        univ.biUnion (fun j => row σ (R (e (.inr j))) v) := by
      ext x
      simp [row,second]
      grind
    rw [hh]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
  have he : (joined (c.discarded e) univ).degree v +
      (∑ j, (row σ (R (e (.inr j))) v).card) ≤ l*2 := by
    refine (Nat.add_le_add_right (Payment.degree_sum _ _) _).trans ?_
    rw [← sum_add_distrib]
    exact (sum_le_sum (s := univ) (fun j _ => hR.space (e (.inr j)) v)).trans (by simp)
  have := h v
  omega

end LinearArboricity.Payment.Prime.Marked
