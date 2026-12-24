import LinearArboricity.PaymentTogether

/-! Accounting across a stage. Subtract the payments now and
allow one disjoint join graph per color in the second step. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ} {q t ε K ι : ℝ} {M G H : SimpleGraph V} {X Y S : Finset V}
    {T : I → Task V k} {r : ℕ} {v u : V} {j : I} {c : Fin k} {U : Finset (Finset V)} {a : Bool}
    {p : ∀ i, Plan (T i)} {w : Job p} {e : V × V} {x : Job p → V × V}

open Job Waiting

attribute [local instance 2500] Body.adjDec

variable {ks : List ℕ} {i : Fin ks.length} {J D : SimpleGraph V}
    {Q : Fin ks.length → SimpleGraph V}
    {m : Fin ks.length → V → ℕ} {b : V → ℕ}

namespace Chosen

variable (h : Chosen T d r q t ε K ι X M U p x)
include h

lemma accounting (hs : State J Q m b i.val D)
    (hq : (T j).Q = Q i) (hm : ∀ v, ∑ c, (T j).tag c v = m i v) (v : V) :
    (D \ paid p x j).degree v =
      (b v + ∑ l ∈ pending ks (i.val+1), m l v) + ∑ c, tokens p x j c v := by
  have hi : i ∈ pending ks i.val := by simp [pending]
  have hl : paid p x j ≤ D := (h.in_pool j).trans (hq.symm ▸ hs.pools i hi)
  have he := Waiting.removed hl v
  have hh : (∑ c, tokens p x j c v) + (paid p x j).degree v = ∑ c, (T j).tag c v := h.row_balance j v
  rw [hm] at hh
  rw [hs.count, pending_step, sum_insert (by simp [pending])] at he
  omega

lemma future (hs : State J Q m b i.val D) (ha : Apart Q (waiting i))
    (hq : (T j).Q = Q i) (l : Fin ks.length) (hl : l ∈ pending ks (i.val+1)) :
    Q l ≤ D \ paid p x j := by
  have hi : i ∈ waiting i := by simp [waiting]
  have hn := (mem_filter.mp hl).2
  have he : l ∈ waiting i := mem_filter.mpr ⟨mem_univ _, show i.val ≤ l.val by omega⟩
  intro u v huv
  refine ⟨hs.pools l he huv, fun hx => ?_⟩
  have hp := h.in_pool j hx
  rw [hq] at hp
  have := ha i hi l he u v hp huv
  omega

theorem finish (hs : State J Q m b i.val D) (ha : Apart Q (waiting i))
    (hq : (T j).Q = Q i) (hr : (T j).R = free D Q i)
    (hm : ∀ v, ∑ c, (T j).tag c v = m i v) (F : Fin k → SimpleGraph V)
    (hf : Apart F univ) (hl : ∀ c, F c ≤ (T j).R ⊔ unused p x j)
    (hc : ∀ c v, (F c).degree v = tokens p x j c v) :
    State J Q m b (i.val+1) ((D \ paid p x j) \ joined F univ) := by
  have hi : i ∈ waiting i := by simp [waiting]
  have lower (c) : F c ≤ D \ paid p x j := by
    intro u v he
    rcases hl c he with hR | hQ
    · rw [hr] at hR
      refine ⟨hR.1, fun hP => hR.2 ⟨i,hi,?_⟩⟩
      rw [← hq]
      exact h.in_pool _ hP
    · exact ⟨hs.pools i hi (hq ▸ hQ.1), hQ.2⟩
  refine ⟨fun _ _ he => hs.sub he.1.1, ?_, ?_⟩
  · intro l hh u v he
    refine ⟨h.future hs ha hq l hh he, ?_⟩
    rintro ⟨c,_,hu⟩
    have hn := (mem_filter.mp hh).2
    have hw : l ∈ waiting i := mem_filter.mpr ⟨mem_univ _, show i.val ≤ l.val by omega⟩
    rcases hl c hu with hR | hQ
    · rw [hr] at hR
      exact hR.2 ⟨l,hw,he⟩
    · have hp := ha i hi l hw u v (hq ▸ hQ.1) he
      omega
  · intro v
    have hh := remove_many (fun c _ => lower c) hf v
    rw [h.accounting hs hq hm] at hh
    simp_rw [hc] at hh
    exact Nat.add_right_cancel hh

end Chosen

end LinearArboricity.Payment
