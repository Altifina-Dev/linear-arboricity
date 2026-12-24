import LinearArboricity.WaitingFresh

/-! E1 or E2 in the tracing argument, with integer thresholds. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Trace

variable {F : Type*} {n l t : ℕ} {f : ℕ → F}

lemma propagate (ht : 0 < t)
    (h : ∀ i, i+l ≤ n → 3*t < (chunk f i l).card)
    (hn : ∀ a b, ¬ Window f n l t a b)
    (j : ℕ) (hj : j*l+l ≤ n) : t ≤ (newSigns f (j*l) (j*l+l)).card := by
  induction j with
  | zero =>
    simp only [zero_mul,zero_add] at hj ⊢
    have hh := chunk_le (f := f) (j := 0) (k := 0) (l := l)
      (by simp [seen])
    have he := h 0 (by omega)
    simp [newSigns] at hh
    unfold newSigns
    omega
  | succ j ih =>
    rw [Nat.succ_mul] at hj ⊢
    have hp := ih (by omega)
    obtain ⟨k,hk,hk',he⟩ := gap ht hp (by omega)
    have hh (a) (ha : a ∈ Ico (j*l+l) (j*l+l+l)) : f a ∉ seen f k := by
      intro hx
      have hk0 : 0 < k := by
        obtain ⟨r,hr,_⟩ := mem_image.mp hx
        exact (Nat.zero_le r).trans_lt (mem_range.mp hr)
      obtain ⟨ha,ha'⟩ := mem_Ico.mp ha
      have hs : newSigns f k (j*l+l) ⊆ newSigns f k a :=
        sdiff_subset_sdiff (seen_mono f ha) (Subset.refl _)
      exact hn k a ⟨hk0,by omega,by omega,by omega,
        he.ge.trans (card_le_card hs),.inr hx⟩
    have h' := chunk_le hh
    have := h _ hj
    omega

theorem window (ht : 0 < t) (hl : 0 < l) (hn : 2*l ≤ n)
    (h : ∀ i, i+l ≤ n → 3*t < (chunk f i l).card) :
    ∃ a b, Window f n l t a b := by
  by_contra! h'
  let j := n/l-1
  have hj : 1 ≤ j := Nat.sub_le_sub_right ((Nat.le_div_iff_mul_le hl).mpr hn) 1
  have he : j*l+l = n/l*l := by
    rw [← Nat.succ_mul, show j.succ=n/l by unfold j; unfold j at hj; omega]
  have hs : j*l+l ≤ n := he.trans_le (Nat.div_mul_le_self n l)
  have hc := propagate ht h h' j hs
  have hx : n/l*l+n%l = n := by rw [Nat.mul_comm,Nat.div_add_mod]
  have hy := Nat.mod_lt n hl
  have hu : newSigns f (j*l) (j*l+l) ⊆ newSigns f (j*l) n :=
    sdiff_subset_sdiff (seen_mono f hs) (Subset.refl _)
  exact h' (j*l) n ⟨Nat.mul_pos hj hl,by omega,by omega,le_rfl,
    hc.trans (card_le_card hu),.inl rfl⟩

end LinearArboricity.Terminal.Trace
