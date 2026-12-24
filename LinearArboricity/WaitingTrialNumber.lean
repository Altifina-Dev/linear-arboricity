import LinearArboricity.WaitingTrialSigns

/-! The two signs occur equally often at each slot. On a retained
vertex the slot determines its pair. At the other vertices each sign
can be assigned to the two available positions in arbitrary order. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project.Input
open Signs Splitting Links

variable {V U I : Type*} [Fintype V] [Fintype I] [Fintype U]
    {G : SimpleGraph V} {T K : Finset V} {p : V → V → Bool}
    {Q : Finset (Option U)} {D : Input V I U} {x : Edge G I Q → Bool}

noncomputable def pile (D : Input V I U) (K : Finset V) (p : V → V → Bool)
    (x : Edge G I Q → Bool) (a : V × Bool) (b : Bool) :=
  (endsAt (D.ends G K p Q) univ (.inl a)).filter fun e => x e.1 = b

private lemma tail_at {E A : Type*} {g : Ends E A} {S : Finset E} {a : A} {e : Signs.Dart E}
    (he : e ∈ endsAt g S a) : tail g e = a := (mem_filter.mp he).2

lemma slot_coeff {a : V × Bool} {e : Signs.Dart (Edge G I Q)}
    (he : e ∈ endsAt (D.ends G K p Q) univ (.inl a)) :
    D.signs G Q e.1 e.2 = true := by
  have he := tail_at he
  rcases e with ⟨e|i,b⟩
  · rfl
  · cases b
    · rfl
    · simp [tail,ends] at he

lemma pile_size (h : D.Full G K p) (hx : D.Solution G K p Q x) (a : V × Bool) (b : Bool) :
    2 * (D.pile K p x a b).card = slots K a := by
  let F := endsAt (D.ends G K p Q) univ (.inl a)
  have hc : F.card = slots K a :=
    (count_ends _ _ _).trans ((D.degree_slot _ _ _ _ _).trans (h a))
  let P := positive (D.signs G Q) x
  have hh : (F.filter P).card = (F.filter fun e => ¬P e).card :=
    halves _ _ ((end_sum _ _ _ _ _).trans (hx (.inl a) (by simp)))
  have ht : (F.filter P).card + (F.filter fun e => ¬P e).card = F.card := by
    rw [← card_union_of_disjoint (disjoint_filter_filter_neg _ _ _), filter_union_filter_neg_eq]
  cases b
  · have he : D.pile K p x a false = F.filter fun e => ¬P e := by
      refine filter_congr fun e he => ?_
      simp [P,positive,slot_coeff he]
    rw [he]
    omega
  · have he : D.pile K p x a true = F.filter P := by
      refine filter_congr fun e he => ?_
      simp only [P,positive,slot_coeff he]
      exact eq_comm
    rw [he]
    omega

structure Numbering (D : Input V I U) (K : Finset V) (p : V → V → Bool)
    (x : Edge G I Q → Bool) where
  number : V × Bool → Bool → Signs.Dart (Edge G I Q) → Bool
  fixed : ∀ a b e, a.1 ∈ K → number a b e = a.2
  unique : ∀ a b, Set.InjOn (number a b) ↑(D.pile K p x a b)

theorem number (h : D.Full G K p) (hx : D.Solution G K p Q x) :
    Nonempty (D.Numbering K p x) := by
  have hh (a : V × Bool) (b : Bool) : ∃ f : Signs.Dart (Edge G I Q) → Bool,
      (∀ e, a.1 ∈ K → f e = a.2) ∧ Set.InjOn f ↑(D.pile K p x a b) := by
    have hc := pile_size h hx a b
    by_cases ha : a.1 ∈ K
    · simp [slots,ha] at hc
      refine ⟨fun _ => a.2,fun _ _ => rfl,?_⟩
      intro e he e' he' _
      exact card_le_one.mp (show (D.pile K p x a b).card ≤ 1 by omega) _ he _ he'
    · have ht : Fintype.card ↥(D.pile K p x a b) ≤ Fintype.card Bool := by
        rw [Fintype.card_coe,Fintype.card_bool]
        simp only [slots,if_neg ha] at hc
        split at hc <;> omega
      obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ht
      refine ⟨fun e => if he : e ∈ D.pile K p x a b then f ⟨e,he⟩ else false,
        fun _ h => False.elim (ha h),?_⟩
      intro e he e' he' h
      change e ∈ D.pile K p x a b at he
      change e' ∈ D.pile K p x a b at he'
      dsimp only at h
      rw [dif_pos he,dif_pos he'] at h
      exact congrArg Subtype.val (f.injective h)
  choose f hf hu using hh
  exact ⟨f,hf,hu⟩

end LinearArboricity.Terminal.Project.Input
