import LinearArboricity.CutTransferOutside

/-! Abstract pairs of opposite ports. A change at one expander merges two circuits. -/

open Finset Equiv
open scoped Classical

namespace LinearArboricity.Cut.Join

variable {U I : Type*} [Fintype U] {p q : U → U} {c : U → I} {b : U → Bool} {x y : U}

structure Pairing (p : U → U) : Prop where
  inverse : Function.Involutive p
  free : ∀ x, p x ≠ x

def Stable (p : U → U) (g : U → Bool) := ∀ u, g u = g (p u)

def Linked (p q : U → U) (x y : U) :=
  ∀ g, Stable p g → Stable q g → g x = g y

structure Abstract (q : U → U) (c : U → I) (b : U → Bool) : Prop extends Pairing q where
  color : ∀ x, c (q x) = c x
  side : ∀ x, b (q x) ≠ b x

noncomputable def exchange (q : U → U) (x y : U) (u : U) :=
  swap x y (q (swap x y u))

omit [Fintype U] in
theorem Pairing.even (a : Pairing p) {S : Finset U} (h : ∀ z ∈ S, p z ∈ S) :
    S.card % 2 = 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp
    have hp := h _ hx
    have hh := a.free x
    have hr : p x ∈ S.erase x := mem_erase.mpr ⟨hh,hp⟩
    have ht := ih _ ((erase_ssubset hr).trans (erase_ssubset hx)) (by
      intro z hz
      obtain ⟨h₁,h₂⟩ := mem_erase.mp hz
      obtain ⟨h₃,h₄⟩ := mem_erase.mp h₂
      refine mem_erase.mpr ⟨fun he ↦ h₃ (a.inverse.injective he),
        mem_erase.mpr ⟨fun he ↦ h₁ ?_,h _ h₄⟩⟩
      exact (a.inverse z).symm.trans (congrArg p he))
    rw [card_erase_of_mem hr,card_erase_of_mem hx] at ht
    have hi := card_pos.mpr (show (S.erase x).Nonempty from ⟨_,hr⟩)
    rw [card_erase_of_mem hx] at hi
    omega

omit [Fintype U] in
theorem Abstract.exchange (a : Abstract q c b) (hc : c x = c y) (hb : b x = b y) :
    Abstract (Join.exchange q x y) c b := by
  have hh (z) : c (swap x y z) = c z ∧ b (swap x y z) = b z := by
    by_cases h : z = x
    · simp [h,hc,hb]
    by_cases h' : z = y
    · simp [h',hc,hb]
    simp [swap_apply_of_ne_of_ne h h']
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro z
    simp [Join.exchange,a.inverse _]
  · intro z hz
    have hi := congrArg (swap x y) hz
    simp only [Join.exchange,swap_apply_self] at hi
    exact a.free _ hi
  · intro z
    rw [Join.exchange,(hh _).1,a.color,(hh _).1]
  · intro z
    rw [Join.exchange,(hh _).2]
    exact (a.side _).trans_eq (hh _).2

theorem merge_pairs (a : Pairing p) (e : Pairing q) (h : ¬ Linked p q x y)
    (g : U → Bool) (hp : Stable p g) (hq : Stable (exchange q x y) g) :
    g x = g y ∧ Stable q g := by
  unfold Linked at h
  push_neg at h
  obtain ⟨f,hf,hf',hn⟩ := h
  have he (z : U) : g (swap x y z) = g (swap x y (q z)) := by
    simpa [exchange] using hq (swap x y z)
  have hg : g x = g y := by
    by_contra hh
    let S := univ.filter fun z ↦ f z = f x ∧ g z = g x
    have hx : x ∈ S := by simp [S]
    have h₁ : S.card % 2 = 0 := a.even (by
      intro z hz
      obtain ⟨_,hz₁,hz₂⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_univ _,(hf z).symm.trans hz₁,(hp z).symm.trans hz₂⟩)
    have h₂ : (S.erase x).card % 2 = 0 := e.even (by
      intro z hz
      obtain ⟨hz,hz'⟩ := mem_erase.mp hz
      obtain ⟨_,hz₁,hz₂⟩ := mem_filter.mp hz'
      have hi : z ≠ y := fun h ↦ hn (hz₁.symm.trans (congrArg f h))
      have hqf := (hf' z).symm.trans hz₁
      have hj : q z ≠ y := fun h ↦ hn (hqf.symm.trans (congrArg f h))
      have hd := he z
      rw [swap_apply_of_ne_of_ne hz hi] at hd
      have hk : q z ≠ x := by
        intro h
        rw [h,swap_apply_left] at hd
        exact hh (hz₂.symm.trans hd)
      rw [swap_apply_of_ne_of_ne hk hj] at hd
      exact mem_erase.mpr ⟨hk,mem_filter.mpr ⟨mem_univ _,hqf,hd.symm.trans hz₂⟩⟩)
    rw [card_erase_of_mem hx] at h₂
    have := card_pos.mpr (show S.Nonempty from ⟨_,hx⟩)
    omega
  have hs (z) : g (swap x y z) = g z := by
    by_cases h : z = x
    · simp [h,hg]
    by_cases h' : z = y
    · simp [h',hg]
    rw [swap_apply_of_ne_of_ne h h']
  exact ⟨hg,fun z ↦ (hs _).symm.trans ((he z).trans (hs _))⟩

noncomputable def together (p q : U → U) :=
  univ.filter fun z : U × U ↦ Linked p q z.1 z.2

theorem abstract_pairs (a : Pairing p) (hq : Abstract q c b) :
    ∃ r : U → U, Abstract r c b ∧ ∀ x y, c x = c y → Linked p r x y := by
  let S := univ.filter fun r ↦ Abstract r c b
  obtain ⟨r,hr,hmax⟩ := exists_max_image S (fun r ↦ (together p r).card)
    ⟨q,mem_filter.mpr ⟨mem_univ _,hq⟩⟩
  have he := (mem_filter.mp hr).2
  have same (x y) (hc : c x = c y) (hb : b x = b y) : Linked p r x y := by
    by_contra hn
    let s := exchange r x y
    have hs : s ∈ S := mem_filter.mpr ⟨mem_univ _,he.exchange hc hb⟩
    have hh := merge_pairs a he.toPairing hn
    have hi : together p r ⊆ together p s := by
      intro z hz
      refine mem_filter.mpr ⟨mem_univ _,fun g hp hq ↦ ?_⟩
      exact (mem_filter.mp hz).2 g hp (hh g hp hq).2
    have hf := eq_of_subset_of_card_le hi (hmax _ hs)
    have hxy : (x,y) ∈ together p s :=
      mem_filter.mpr ⟨mem_univ _,fun g hp hq ↦ (hh g hp hq).1⟩
    rw [← hf] at hxy
    exact hn (mem_filter.mp hxy).2
  refine ⟨r,he,fun x y hc ↦ ?_⟩
  by_cases hb : b x = b y
  · exact same x y hc hb
  have he' : b x = b (r y) := by
    have := he.side y
    cases hx : b x <;> cases hy : b y <;> cases hz : b (r y) <;> grind
  exact fun g hp hq ↦ (same x (r y) (hc.trans (he.color y).symm) he' g hp hq).trans (hq y).symm

end LinearArboricity.Cut.Join
