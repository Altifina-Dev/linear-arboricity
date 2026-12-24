import LinearArboricity.CutTransferPrune

/-! A breadth-first layer with short paths between any pair through the earlier layers. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut.Quad

variable {U : Type*} {R : U → U → Prop} {S A B D H : Finset U} {c : U → Bool}
    {d k r : ℕ} {u v x y : U}

def Joined (R : U → U → Prop) (H : Finset U) (d : ℕ) (u v : U) :=
  ∃ P : List U, P.Nodup ∧ (∀ x ∈ P, x ∈ H) ∧ P.length ≤ 2*d ∧ P.length % 2 = 1 ∧
    (u :: (P ++ [v])).IsChain R

theorem joined_next (hd : Disjoint A H) (hu : u ∈ A) (hv : v ∈ A)
    (hxu : R x u) (hvy : R v y) (hj : u ≠ v → Joined R H d u v) :
    Joined R (A ∪ H) (d+1) x y := by
  by_cases he : u = v
  · subst v
    exact ⟨[u], by simp, by simpa using mem_union_left H hu, by simp; omega, rfl, by simp [hxu,hvy]⟩
  obtain ⟨P,hn,hs,hl,hp,hc⟩ := hj he
  have hn' (z) (hz : z ∈ A) : z ∉ P := fun h ↦ disjoint_left.mp hd hz (hs z h)
  refine ⟨u :: (P ++ [v]), ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_cons, List.nodup_append]
    refine ⟨by simp [hn' _ hu, he], hn, by simp, ?_⟩
    intro a ha b hb hab
    obtain rfl : b = v := List.mem_singleton.mp hb
    exact hn' _ hv (hab ▸ ha)
  · intro z hz
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | hz | rfl
    · exact mem_union_left _ hu
    · exact mem_union_right _ (hs _ hz)
    · exact mem_union_left _ hv
  · simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  · simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  · rw [List.cons_append, List.append_assoc, List.isChain_cons_cons]
    exact ⟨hxu, List.isChain_cons_append_cons_cons.mpr ⟨hc, hvy, by simp⟩⟩

noncomputable def ahead (R : U → U → Prop) (S A H : Finset U) :=
  S.filter fun y ↦ y ∉ H ∧ ∃ x ∈ A, R x y

structure Wave (R : U → U → Prop) (c : U → Bool) (S A H : Finset U) (d : ℕ) : Prop where
  current : A ⊆ S
  earlier : H ⊆ S
  disjoint : Disjoint A H
  pure : ∀ x ∈ A, ∀ y ∈ A, c x = c y
  closed : ∀ x ∈ S, ∀ y ∈ H, R x y → x ∈ A ∪ H
  joined : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Joined R H d x y

namespace Wave

variable (h : Wave R c S A H d)

theorem start (R : U → U → Prop) (c : U → Bool) (hx : x ∈ S) :
    Wave R c S {x} ∅ 0 := by
  constructor <;> simp [hx]

include h

theorem future (hc : ∀ x y, R x y → c x ≠ c y) :
    Disjoint (ahead R S A H) (A ∪ H) := by
  refine disjoint_left.mpr fun y hy hh ↦ ?_
  obtain ⟨_, hy', x, hx, hr⟩ := mem_filter.mp hy
  exact hc x y hr (h.pure x hx y ((mem_union.mp hh).resolve_right hy'))

theorem advance (hs : ∀ x y, R x y → R y x) (hc : ∀ x y, R x y → c x ≠ c y) :
    Wave R c S (ahead R S A H) (A ∪ H) (d+1) := by
  refine ⟨filter_subset _ _, union_subset h.current h.earlier, h.future hc, ?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨_, _, a, ha, hr⟩ := mem_filter.mp hx
    obtain ⟨_, _, b, hb, hr'⟩ := mem_filter.mp hy
    have hu := h.pure a ha b hb
    have hi := hc a x hr
    have hj := hc b y hr'
    cases h₁ : c a <;> cases h₂ : c x <;> cases h₃ : c y <;> grind
  · intro x hx y hy hr
    by_cases he : x ∈ A ∪ H
    · exact mem_union_right _ he
    have hi := (mem_union.mp hy).resolve_right fun hv ↦ he (h.closed x hx y hv hr)
    exact mem_union_left _ (mem_filter.mpr
      ⟨hx, fun hh ↦ he (mem_union_right _ hh), y, hi, hs _ _ hr⟩)
  · intro x hx y hy _
    obtain ⟨_, _, a, ha, hr⟩ := mem_filter.mp hx
    obtain ⟨_, _, b, hb, hr'⟩ := mem_filter.mp hy
    exact joined_next h.disjoint ha hb (hs _ _ hr) hr' (h.joined a ha b hb)

end Wave
end LinearArboricity.Cut.Quad
