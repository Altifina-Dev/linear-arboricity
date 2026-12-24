import LinearArboricity.Allowed
import LinearArboricity.KernelCycles
import LinearArboricity.WaitingDirections

/-! Section 9.2.4. Critical pairs are recorded as sets of other
endpoints, since the real graph is simple. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Separation
open Potential Splitting Terminal.Directions Scale

universe u

variable {V : Type u} [Fintype V] {G H F D : SimpleGraph V} {U X : Finset V}
    {r : V → ℕ} {a m : ℝ} {d g K l : ℕ} {x y z : V}

noncomputable def back (F : SimpleGraph V) (g : ℕ) (x : V) :=
  univ.filter fun y => ∃ (e : F.Adj x y) (q : F.Walk y x),
    (q.cons e).IsCycle ∧ (q.cons e).length ≤ g

def marked (F : SimpleGraph V) (U X : Finset V) (r : V → ℕ) (g : ℕ) (x y : V) : Prop :=
  (x ∉ U ∧ r x < r y) ∨ y ∈ back F g x ∨ y ∈ X

noncomputable def critical (G F : SimpleGraph V) (U X : Finset V)
    (r : V → ℕ) (g : ℕ) (x : V) :=
  (G.neighborFinset x).filter (marked F U X r g x)

def Separated (G F : SimpleGraph V) (U X : Finset V) (r : V → ℕ) (g : ℕ) : Prop :=
  ∀ x, (critical G F U X r g x).card ≤ 1

theorem back_returns (F : SimpleGraph V) (g : ℕ) (x : V) :
    Returns F x g (back F g x) := fun _ h => (mem_filter.mp h).2

theorem critical_bound {E : Finset (Sym2 V)} (hd : Transfer.Large K d)
    (hj : (l : ℝ) ≤ Real.log d ^ 2) (hm : 0 < m) (h : Allowed H E d g l m m)
    (hs : F ≤ H) (he : ∀ e ∈ F.edgeSet, e ∈ E)
    {t : ℕ} (ht : x ∉ U → (ahead G univ r x).card ≤ t) (X : Finset V) :
    (critical G F U X r g x).card < t + 2 * excess d + degIn G X x := by
  let A := if x ∈ U then ∅ else ahead G univ r x
  have ha : A.card ≤ t := by
    unfold A
    split
    · simp
    · exact ht ‹_›
  have hb := h.last hd hj hm hs he (back_returns F g x)
  have hc : critical G F U X r g x ⊆
      (A ∪ back F g x) ∪ (G.neighborFinset x ∩ X) := by
    intro y hy
    obtain ⟨hy,hc⟩ := mem_filter.mp hy
    rcases hc with ⟨hx,hh⟩|hh|hh
    · exact mem_union_left _ (mem_union_left _ (by
        rw [show A = ahead G univ r x from if_neg hx]
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨hy,mem_univ _⟩,hh⟩))
    · exact mem_union_left _ (mem_union_right _ hh)
    · exact mem_union_right _ (mem_inter.mpr ⟨hy,hh⟩)
  exact lt_of_le_of_lt ((card_le_card hc).trans (card_union_le _ _))
    (Nat.add_lt_add_right (lt_of_le_of_lt (card_union_le _ _) (by omega)) _)

theorem reaches_back {p : G.Walk x x} (hp : p.IsCycle) (hl : p.length ≤ g)
    (he : ∀ e ∈ p.edges, e ∈ F.edgeSet) : p.snd ∈ back F g x := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have hc := hp.transfer he
  have hh : (p.transfer F he).length ≤ g := by simpa using hl
  cases p with
  | nil => have ht := hp.three_le_length; simp at ht
  | @cons _ y _ h q =>
    rw [Walk.snd_cons]
    exact ⟨he s(x,y) (by simp),q.transfer F (fun e he' => he e (by simp [he'])),hc,hh⟩

theorem Separated.mono (h : Separated G F U X r g) (hs : D ≤ G) :
    Separated D F U X r g := by
  intro x
  apply le_trans _ (h x)
  apply card_le_card
  intro y hy
  obtain ⟨ha,hb⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr (hs ((mem_neighborFinset _ _ _).mp ha)),hb⟩

theorem Separated.forward (h : Separated G F U X r g) (x : V) (hx : x ∉ U) :
    (ahead G univ r x).card ≤ 1 := by
  apply le_trans _ (h x)
  apply card_le_card
  intro y hy
  obtain ⟨ha,hb⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨(mem_inter.mp ha).1,Or.inl ⟨hx,hb⟩⟩

theorem Separated.girth (h : Separated G F U X r g) (hk : Kernel H univ U r a)
    (hi : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → F.Adj x y) : Girth G g := by
  intro x p hp
  by_contra! hl
  have hc := hk.cycles h.forward hp
  have he : ∀ e ∈ p.edges, e ∈ F.edgeSet := by
    rintro ⟨y,z⟩ hy
    exact hi y (hc _ (p.fst_mem_support_of_mem_edges hy)) z
      (hc _ (p.snd_mem_support_of_mem_edges hy)) (p.edges_subset_edgeSet hy)
  have first {q : G.Walk x x} (hq : q.IsCycle) (hl : q.length ≤ g)
      (he : ∀ e ∈ q.edges, e ∈ F.edgeSet) : q.snd ∈ critical G F U X r g x := by
    exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr
      (q.edges_subset_edgeSet (Cycles.first_edge hq.not_nil)),Or.inr (Or.inl
        (reaches_back hq hl he))⟩
  have hf := first hp hl he
  have hb := first hp.reverse (by simpa using hl) (by simpa using he)
  rw [Walk.snd_reverse] at hb
  exact hp.snd_ne_penultimate (card_le_one.mp (h x) _ hf _ hb)

theorem Separated.distance (h : Separated G F U X r g)
    (hx : G.Adj x y) (hz : G.Adj y z) (hne : x ≠ z) (hb : x ∈ X) : z ∉ X := by
  intro hc
  apply hne
  apply card_le_one.mp (h y)
  · exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr hx.symm,Or.inr (Or.inr hb)⟩
  · exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr hz,Or.inr (Or.inr hc)⟩

theorem Separated.four (h : Separated G F U X r g) {v w : V}
    (h₁ : G.Adj v x) (h₂ : G.Adj x y) (h₃ : G.Adj y z) (h₄ : G.Adj z w)
    (e₁ : v ≠ y) (e₂ : x ≠ z) (e₃ : y ≠ w) :
    (v ∉ X ∧ x ∉ X) ∨ (x ∉ X ∧ y ∉ X) ∨ (y ∉ X ∧ z ∉ X) ∨ (z ∉ X ∧ w ∉ X) := by
  have ha := h.distance h₂ h₃ e₂
  have hb := h.distance h₁ h₂ e₁
  have hc := h.distance h₃ h₄ e₃
  tauto

end LinearArboricity.Separation
