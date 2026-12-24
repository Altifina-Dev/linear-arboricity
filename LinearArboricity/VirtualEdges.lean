import LinearArboricity.FirstSplit
import LinearArboricity.WaitingTags

/-! Give each bipartite expander its own category. Two extra bits
suffice for all real edges outside the kernel. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Potential

universe u v
variable {V : Type u} [Fintype V] {C : Type v} [Fintype C]
    {G H : SimpleGraph V} {U X : Finset V} {o : V → V → Bool}
    {T E Y M : Finset (Sym2 V)} {c : V → V → C} {e : Sym2 V}
    {i j : Bool} {x y : V} {k d K : ℕ}

variable {b : Sym2 V → Bool} {α : ℝ} {f : Sym2 V → ℝ} {p : C}

variable {P : Finset (Sym2 V)} {B : Finset ↥P} {a : V → V → ℕ}
    {m : ℝ} {g l : ℕ} {cost : Bool → ℕ}

open Transfer Protect Signs Scale

variable {L N : SimpleGraph V} {J : Type*} [Fintype J] {μ : J → V → ℝ} {w : J → ℝ}
    {r : V → ℕ} {u : ℕ} {Z : Bool → Finset (Sym2 V)}

variable {ks : List ℕ} {s : ℕ} {cat : Finset V → V → V → C}

variable {A : Finset (SimpleGraph V)} {D W : SimpleGraph V} {v : V}
    {junk : Finset V → V → V → Bool × Bool}

noncomputable def tagCat (A : Finset (SimpleGraph V))
    (junk : Finset V → V → V → Bool × Bool) (X : Finset V) (x y : V) :
    SimpleGraph V ⊕ (Bool × Bool) :=
  if h : ∃ J ∈ A, J.Adj x y then .inl h.choose else .inr (junk X x y)

theorem tagCat_iff (h : Body.Family W d A) (hj : D ∈ A) :
    tagCat A junk X x y = .inl D ↔ D.Adj x y := by
  unfold tagCat
  split_ifs with he
  · have hh := he.choose_spec
    rw [Sum.inl.injEq]
    exact ⟨fun he => he ▸ hh.2,fun ha => h.unique _ hh.1 D hj x y hh.2 ha⟩
  · exact iff_of_false (by simp) (fun ha => he ⟨D,hj,ha⟩)

def portion (D : SimpleGraph V) (T : Finset (Sym2 V)) : SimpleGraph V where
  Adj x y := D.Adj x y ∧ s(x,y) ∈ T
  symm _ _ h := ⟨h.1.symm,Sym2.eq_swap ▸ h.2⟩
  loopless _ h := h.1.ne rfl

omit [Fintype V] in
theorem portion_sub (D : SimpleGraph V) (T : Finset (Sym2 V)) : portion D T ≤ D :=
  fun _ _ he => he.1

theorem portion_full (h : D ≤ W) : portion D (edgeList W) = D := by
  apply le_antisymm (portion_sub _ _)
  exact fun _ _ he => ⟨he,mem_list.mpr (h he)⟩

theorem no_virtual (h : Body.Bundle W d A H) (hj : D ∈ A)
    (hs : ∀ e ∈ E, e ∈ H.edgeSet) (ha : D.Adj x y) : s(x,y) ∉ E :=
  fun he => h.apart D hj x y (hs _ he) ha

omit [Fintype V] [Fintype C] in
theorem in_category :
    e ∈ category T E o c x i p ↔
      e ∈ occupied T o x i ∧ e ∉ E ∧ c x (extremity o (!i) e) = p := mem_filter

theorem virtual_iff (h : Body.Bundle W d A H) (hj : D ∈ A)
    (hs : E ⊆ kernelSet H U) (ho : DirectedSet T o) :
    e ∈ category T E o (tagCat A junk X) x i (.inl D) ↔
      ∃ y, (portion D T).Adj x y ∧ o x y = i ∧ s(x,y) = e := by
  constructor
  · intro hm
    obtain ⟨hw,_,hc⟩ := in_category.mp hm
    obtain ⟨he,hx⟩ := mem_occupied.mp hw
    have hh := extremity_edge o i e
    have ht := ho.oriented he i
    rw [hx] at hh ht
    have ha := (tagCat_iff h.family hj).mp hc
    exact ⟨_,⟨ha,hh.symm ▸ he⟩,ht,hh⟩
  · rintro ⟨y,ha,hy,rfl⟩
    obtain ⟨hx,hh⟩ := ho.at_end ha.2 hy
    refine in_category.mpr ⟨mem_occupied.mpr ⟨ha.2,hx⟩,?_,?_⟩
    · exact no_virtual h hj (fun e he => mem_edgeFinset.mp (mem_filter.mp (hs he)).1) ha.1
    · rw [hh]
      exact (tagCat_iff h.family hj).mpr ha.1

theorem virtual_card (h : Body.Bundle W d A H) (hj : D ∈ A)
    (hs : E ⊆ kernelSet H U) (ho : DirectedSet T o) (x : V) (i : Bool)
    (junk : Finset V → V → V → Bool × Bool) (X : Finset V) :
    (category T E o (tagCat A junk X) x i (.inl D)).card =
      (Balance.piece ((portion D T).neighborFinset x) (o x) i).card := by
  let Z := Balance.piece ((portion D T).neighborFinset x) (o x) i
  have he : category T E o (tagCat A junk X) x i (.inl D) =
      Z.image (fun y => s(x,y)) := by
    ext e
    rw [virtual_iff h hj hs ho]
    simp [Z,Balance.piece,and_assoc]
  rw [he,card_image_of_injective]
  intro y z hyz
  rcases Sym2.eq_iff.mp hyz with h'|h'
  · exact h'.2
  · exact h'.2.trans h'.1

theorem virtual_degree (h : Body.Bundle W d A H) (hj : D ∈ A)
    (hs : E ⊆ kernelSet H U) (ho : DirectedSet T o) (x : V)
    (junk : Finset V → V → V → Bool × Bool) (X : Finset V) :
    (category T E o (tagCat A junk X) x false (.inl D)).card +
      (category T E o (tagCat A junk X) x true (.inl D)).card = (portion D T).degree x := by
  rw [virtual_card h hj hs ho,virtual_card h hj hs ho,Balance.piece_count]
  rfl

end LinearArboricity.Splitting
