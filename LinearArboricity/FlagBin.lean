import LinearArboricity.FirstCritical

/-! Identify a bin for each copy with its oriented critical pairs. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

open Separation

noncomputable def flag (F : SimpleGraph V) (S X : Finset V) (a : V → ℕ) (g : ℕ)
    (x y : V) : ULift.{u} Bool := ⟨decide (marked F S X a g x y)⟩

variable {F H : SimpleGraph V} {T : Finset (Sym2 V)} {o : V → V → Bool}
    {X S : Finset V} {a : V → ℕ} {g : ℕ} {e : Sym2 V} {x : V} {j : Bool}

theorem mem_bin (ht : T ⊆ edgeList H) (ho : DirectedSet T o) :
    e ∈ category T ∅ o (flag F S X a g) x j ⟨true⟩ ↔
      ∃ y, y ∈ critical (portion H T) F S X a g x ∧ o x y = j ∧ s(x,y) = e := by
  constructor
  · intro hm
    obtain ⟨hw,_,hc⟩ := in_category.mp hm
    obtain ⟨he,hx⟩ := mem_occupied.mp hw
    have hh := extremity_edge o j e
    have hy := ho.oriented he j
    rw [hx] at hh hy
    have ha : (portion H T).Adj x (extremity o (!j) e) :=
      ⟨mem_list.mp (ht (hh.symm ▸ he)),hh.symm ▸ he⟩
    exact ⟨_,mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr ha,by simpa [flag] using hc⟩,
      hy,hh⟩
  · rintro ⟨y,h,hi,rfl⟩
    obtain ⟨hy,hc⟩ := mem_filter.mp h
    have he := ((mem_neighborFinset _ _ _).mp hy).2
    obtain ⟨hx,hh⟩ := ho.at_end he hi
    exact in_category.mpr ⟨mem_occupied.mpr ⟨he,hx⟩,notMem_empty _,by simp [flag,hh,hc]⟩

theorem flag_card (ht : T ⊆ edgeList H) (ho : DirectedSet T o) (F : SimpleGraph V)
    (S X : Finset V) (a : V → ℕ) (g : ℕ) (x : V) (j : Bool) :
    (category T ∅ o (flag F S X a g) x j ⟨true⟩).card =
      (Balance.piece (critical (portion H T) F S X a g x) (o x) j).card := by
  let Z := Balance.piece (critical (portion H T) F S X a g x) (o x) j
  have he : category T ∅ o (flag F S X a g) x j ⟨true⟩ = Z.image (fun y => s(x,y)) := by
    ext e
    rw [mem_bin ht ho]
    simp [Z,Balance.piece,and_assoc]
  rw [he,card_image_of_injective]
  intro y z hyz
  rcases Sym2.eq_iff.mp hyz with h'|h'
  · exact h'.2
  · exact h'.2.trans h'.1

end LinearArboricity.Channel
