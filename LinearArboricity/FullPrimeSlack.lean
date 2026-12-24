import LinearArboricity.FullPrimePrepare
import LinearArboricity.PrimeDeal

/-! A marked position joins its ordinary site to an auxiliary vertex
for its class. The latter vertex has budget one. Closed full sets of
vertices are ruled out by the same transfer criterion, counting both
ordinary and marked positions at ordinary vertices. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime.Marked

open Splitting Separation Signs Sockets

universe u

variable {V : Type u} [Fintype V] {k : ℕ} {G F H : SimpleGraph V}
    {X W Z : Finset V} {R C : V → Finset V} {f : V → Fin 3} {i : Fin 3}
    {σ : Spec V} {S : Bag V}

def OpenSets (σ : Spec V) (S : Bag V) (H : SimpleGraph V) (R : V → Finset V) (k : ℕ) :=
  ∀ W : Finset V, W.Nonempty → (∀ v ∈ W, H.degree v + (row σ S v).card = 2*k) →
    (∀ x ∈ W, ∀ y, H.Adj x y → y ∉ attached R x → y ∈ W) → False

abbrev Node (V : Type u) := V × Bool ⊕ Sym2 V

noncomputable def ends (σ : Spec V) (S : Bag V) (H : SimpleGraph V) (R : V → Finset V) :
    Ends (RealEdge H ⊕ ↥S) (Node V)
  | .inl e, b => .inl (points H R e b)
  | .inr e, false => .inl (σ.site e.val,false)
  | .inr e, true => .inr (σ.cls e.val)

noncomputable def limit (R : V → Finset V) (k : ℕ) : Node V → ℕ
  | .inl x => budget R k x
  | .inr _ => 1

lemma ordinary (σ : Spec V) (S : Bag V) (H : SimpleGraph V) (R : V → Finset V)
    (x : V) :
    Signs.degree (ends σ S H R) univ (.inl (x,false)) =
      Signs.degree (points H R) univ (x,false) + (row σ S x).card := by
  rw [Signs.degree,Fintype.sum_sum_type,row,card_filter,← sum_attach S]
  simp [Signs.degree,inc,ends]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> rfl

lemma requested (σ : Spec V) (S : Bag V) (H : SimpleGraph V) (R : V → Finset V)
    (x : V) :
    Signs.degree (ends σ S H R) univ (.inl (x,true)) =
      Signs.degree (points H R) univ (x,true) := by
  rw [Signs.degree,Fintype.sum_sum_type]
  simp [Signs.degree,inc,ends]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> rfl

lemma auxiliary (σ : Spec V) (S : Bag V) (H : SimpleGraph V) (R : V → Finset V)
    (c : Sym2 V) :
    Signs.degree (ends σ S H R) univ (.inr c) = (col σ S c).card := by
  rw [Signs.degree,Fintype.sum_sum_type,col,card_filter,← sum_attach S]
  simp [inc,ends]

lemma fits (h : Request H R k) (hd : ∀ v, H.degree v + (row σ S v).card ≤ 2*k)
    (hh : Small σ S 2) :
    ∀ x, Signs.degree (ends σ S H R) univ x ≤ 2*limit R k x := by
  rintro (⟨v,(_|_)⟩|c)
  · rw [ordinary]
    simp only [limit,budget,Bool.false_eq_true,↓reduceIte]
    have := h.size v
    have := hd v
    have := budget_degree h v
    omega
  · rw [requested]
    exact fits_budget h (fun v => (Nat.le_add_right _ _).trans (hd v)) _
  · rw [auxiliary]
    simpa [limit] using (show (col σ S c).card ≤ 2 by exact_mod_cast hh.cls c)

lemma slack (h : Request H R k) (hd : ∀ v, H.degree v + (row σ S v).card ≤ 2*k)
    (hs : OpenSets σ S H R k) : Slack.Available (ends σ S H R) (limit R k) := by
  intro W hc hf e b he
  let U := univ.filter (fun v => Sum.inl (v,false) ∈ W)
  have he' (v) : v ∈ U ↔ Sum.inl (v,false) ∈ W := by simp [U]
  have hu : U.Nonempty := by
    rcases e with e|e
    · let x := endsOf H e b
      let y := endsOf H e (!b)
      change Sum.inl (x,flagAt R x y) ∈ W at he
      by_cases hxy : y ∈ R x
      · have hh := hc (.inl e) b he
        simp only [ends,points,bins,kind,Bool.not_not] at hh
        change Sum.inl (y,flagAt R y x) ∈ W at hh
        exact ⟨y,(he' _).mpr (by simpa [flagAt,h.separate x y hxy] using hh)⟩
      exact ⟨x,(he' _).mpr (by simpa [flagAt,hxy] using he)⟩
    · refine ⟨σ.site e.val,(he' _).mpr ?_⟩
      cases b
      · exact he
      · exact hc (.inr e) true he
  apply hs U hu
  · intro x hx
    have hh := hf (.inl (x,false)) ((he' _).mp hx)
    rw [ordinary] at hh
    simp only [limit,budget,Bool.false_eq_true,↓reduceIte] at hh
    have := budget_degree h x
    have := h.size x
    have := hd x
    omega
  · intro x hx y ha hn
    have hh : y ∉ R x ∧ x ∉ R y := by simpa [attached] using hn
    let q : RealEdge H := ⟨s(x,y),mem_edgeFinset.mpr ha⟩
    obtain ⟨i,hi,hi'⟩ := ends_at (e := q) (x := x) (y := y) rfl
    have hh' : Sum.inl (points H R q i) ∈ W := by
      simpa [points,bins,kind,hi,hi',flagAt,hh.1] using (he' _).mp hx
    exact (he' _).mpr (by
      simpa [ends,points,bins,kind,hi,hi',flagAt,hh.2] using hc (.inl q) i hh')

end LinearArboricity.Payment.Prime.Marked
