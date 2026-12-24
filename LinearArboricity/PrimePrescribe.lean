import LinearArboricity.PrimeSlack
import LinearArboricity.PrimeRequest
import LinearArboricity.PrimeBins

/-! Detach each requested pair at its source, leaving the other
endpoint at its ordinary vertex. Vacancies stay at ordinary vertices. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Splitting Separation Signs

universe u

variable {V : Type u} [Fintype V] {k : ℕ} {G F H : SimpleGraph V}
    {X : Finset V} {R : V → Finset V}

def OpenSets (H : SimpleGraph V) (R : V → Finset V) (k : ℕ) :=
  ∀ W : Finset V, W.Nonempty → (∀ v ∈ W, H.degree v = 2*k) →
    (∀ x ∈ W, ∀ y, H.Adj x y → y ∉ attached R x → y ∈ W) → False

noncomputable def points (H : SimpleGraph V) (R : V → Finset V) :=
  bins (endsOf H) (kind H (flagAt R))

noncomputable def budget (R : V → Finset V) (k : ℕ) (u : V × Bool) :=
  if u.2 then (R u.1).card / 2 else k - (R u.1).card / 2

lemma budget_degree (h : Request H R k) (v : V) :
    Signs.degree (points H R) univ (v,true) = (R v).card ∧
    Signs.degree (points H R) univ (v,false) + (R v).card = H.degree v := by
  have he : Balance.piece (H.neighborFinset v) (flagAt R v) true = R v := by
    ext y
    simp [Balance.piece,flagAt]
    exact fun hy => (mem_neighborFinset _ _ _).mp (h.sub v hy)
  have hh (i : Bool) : Signs.degree (points H R) univ (v,i) =
      (Balance.piece (H.neighborFinset v) (flagAt R v) i).card := by
    unfold points
    rw [degree_kind]
    apply congrArg Finset.card
    ext y
    simp [Balance.piece]
  rw [hh,hh,he]
  refine ⟨rfl,?_⟩
  have ht := Balance.piece_count (H.neighborFinset v) (flagAt R v)
  rw [he] at ht
  exact ht

lemma fits_budget (h : Request H R k) (hd : ∀ v, H.degree v ≤ 2*k) :
    ∀ x, Signs.degree (points H R) univ x ≤ 2*budget R k x := by
  rintro ⟨v,(_|_)⟩ <;> simp only [budget,Bool.false_eq_true,↓reduceIte]
  all_goals have := h.size v; have := hd v; have := budget_degree h v; omega

lemma slack (h : Request H R k) (hd : ∀ v, H.degree v ≤ 2*k)
    (hs : OpenSets H R k) : Slack.Available (points H R) (budget R k) := by
  intro W hc hf e b he
  let U := univ.filter (fun v => (v,false) ∈ W)
  have he' (v) : v ∈ U ↔ (v,false) ∈ W := by simp [U]
  have hu : U.Nonempty := by
    let x := endsOf H e b
    let y := endsOf H e (!b)
    change (x,flagAt R x y) ∈ W at he
    by_cases hxy : y ∈ R x
    · have hh := hc e b he
      simp only [points,bins,kind,Bool.not_not] at hh
      change (y,flagAt R y x) ∈ W at hh
      exact ⟨y,(he' _).mpr (by simpa [flagAt,h.separate x y hxy] using hh)⟩
    exact ⟨x,(he' _).mpr (by simpa [flagAt,hxy] using he)⟩
  apply hs U hu
  · intro x hx
    have hh := hf (x,false) ((he' _).mp hx)
    simp only [budget,Bool.false_eq_true,↓reduceIte] at hh
    have := budget_degree h x
    have := h.size x
    have := hd x
    omega
  · intro x hx y ha hn
    have hh : y ∉ R x ∧ x ∉ R y := by simpa [attached] using hn
    let q : RealEdge H := ⟨s(x,y),mem_edgeFinset.mpr ha⟩
    obtain ⟨i,hi,hi'⟩ := ends_at (e := q) (x := x) (y := y) rfl
    have hh' : points H R q i ∈ W := by
      simpa [points,bins,kind,hi,hi',flagAt,hh.1] using (he' _).mp hx
    exact (he' _).mpr (by
      simpa [points,bins,kind,hi,hi',flagAt,hh.2] using hc q i hh')

end LinearArboricity.Payment.Prime
