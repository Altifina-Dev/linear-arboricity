import LinearArboricity.Vacancies

/-! The two copies of a vertex in the initial orientation, and
the real positions of each category on each copy. -/

open Finset
open scoped Classical

namespace LinearArboricity.Signs

universe u v w
variable {V : Type u} {E : Type v} {C : Type w} [Fintype E] [Fintype V] [Fintype C]
    {g : Ends E V} {cat : Ends E C} {k : ℕ}

def point (g : Ends E V) (b : E → Bool) (i : Bool) (e : E) :=
  g e (if i then !b e else b e)

noncomputable def positions (g : Ends E V) (b : E → Bool) (x : V) (i : Bool) :=
  univ.filter fun e => point g b i e = x

omit [Fintype V] in
theorem positions_out (g : Ends E V) (b : E → Bool) (x : V) :
    (positions g b x false).card = outgoing g b x := rfl

omit [Fintype V] in
theorem positions_total (g : Ends E V) (b : E → Bool) (x : V) :
    (positions g b x false).card + (positions g b x true).card = degree g univ x := by
  simp only [positions,point,card_filter,← sum_add_distrib,degree]
  apply sum_congr rfl
  intro e _
  by_cases h : b e = true
  · simp [h,inc,add_comm]
  · simp [show b e = false by simpa using h,inc]

omit [Fintype C] in
theorem degree_marked (g : Ends E V) (k : ℕ) (cat : Ends E C) (x : V) (c : C) :
    degree (bins (filled g k) (marked g k cat)) univ (some x,some c) =
      degree (bins g cat) univ (x,c) := by
  simp [degree,Fintype.sum_sum_type,inc,bins,marked,filled]

omit [Fintype C] in
theorem positions_marked (g : Ends E V) (k : ℕ) (cat : Ends E C) (x : V) (c : C)
    (b : Full g k → Bool) (i : Bool) :
    (positions (bins (filled g k) (marked g k cat)) b (some x,some c) i).card =
      (positions (bins g cat) (fun e => b (.inl e)) (x,c) i).card := by
  simp only [positions,card_filter,Fintype.sum_sum_type]
  simp [point,bins,marked,filled]

structure Oriented (g : Ends E V) (k : ℕ) (cat : Ends E C)
    (b : Full g k → Bool) : Prop where
  equal : ∀ x i, (positions (filled g k) b (some x) i).card = k
  split : ∀ x c i,
    2 * (positions (bins g cat) (fun e => b (.inl e)) (x,c) i).card ≤
      degree (bins g cat) univ (x,c) + 1 ∧
    degree (bins g cat) univ (x,c) ≤
      2 * (positions (bins g cat) (fun e => b (.inl e)) (x,c) i).card + 1

theorem orient_filled (hd : ∀ x, degree g univ x ≤ 2*k) (cat : Ends E C) :
    ∃ b, Oriented g k cat b := by
  obtain ⟨b,hb,hc⟩ := balanced_orientation (filled g k) (marked g k cat) (even_filled hd)
  refine ⟨b,?_,?_⟩
  · intro x i
    have hh := hb (some x)
    have ht := positions_total (filled g k) b (some x)
    rw [degree_filled hd,← positions_out] at hh
    rw [degree_filled hd] at ht
    cases i <;> omega
  · intro x c i
    have hh := hc (some x,some c)
    have ht := positions_total (bins g cat) (fun e => b (.inl e)) (x,c)
    rw [← positions_out,positions_marked,degree_marked] at hh
    cases i <;> omega

end LinearArboricity.Signs
