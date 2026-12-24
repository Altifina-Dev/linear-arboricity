import LinearArboricity.PaymentMove

/-! The exact graph at the end of the last stage. All unused edges
fit into the positions of the remainder (§12.1), at each vertex. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V] {d q r n t i : ℕ} {w K D θ ρ : ℝ} {M G J H L M₀ : SimpleGraph V}
    {X Y S Z : Finset V} {U : Finset (Finset V)} {P : Finset (SimpleGraph V)} {ks : List ℕ}
    {L' M' : SimpleGraph V} {a : V → V → ℕ} {rank : V → ℕ} {o : V → V → Bool}
    {R : Finset (Sym2 V)} {E : Fin ks.length → Finset (Sym2 V)}

lemma final_quota {m : ℝ} {k l : ℕ} {T A : Finset (Sym2 V)}
    {C I : Type*} {μ : I → V → ℝ} {W : I → ℝ}
    {cat : Finset V → V → V → C}
    (h : Splitting.History G H S d m a o cat μ W L M Z l k ks n T A L' M' X R E) :
    DirectedSet R o ∧ Quota R o n := by
  induction h with
  | stop _ _ h _ => exact ⟨h.directed,h.quota⟩
  | step _ _ _ _ _ _ ih => exact ih

def parts (H : SimpleGraph V) (P : Finset (SimpleGraph V)) (R : Finset (Sym2 V)) :
    Option ↥P → SimpleGraph V := fun j => portion (j.elim H Subtype.val) R

lemma parts_apart (h : Body.Bundle G d P H) (R : Finset (Sym2 V)) :
    Apart (parts H P R) univ := by
  intro i _ j _ x y hi hj
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact (h.apart _ j.property x y hi.1 hj.1).elim
  | some i =>
    cases j with
    | none => exact (h.apart _ i.property x y hj.1 hi.1).elim
    | some j => exact congrArg some (Subtype.ext (h.family.unique _ i.property _
        j.property x y hi.1 hj.1))

lemma parts_join (h : Body.Bundle G d P H) (R : Finset (Sym2 V)) :
    joined (parts H P R) univ = portion G R := by
  ext x y
  rw [h.cover]
  constructor
  · rintro ⟨(_|i),_,hi⟩
    · exact ⟨Or.inl hi.1,hi.2⟩
    · exact ⟨Or.inr ⟨i.val,i.property,hi.1⟩,hi.2⟩
  · rintro ⟨(he|⟨j,hj,he⟩),hr⟩
    · exact ⟨none,mem_univ _,he,hr⟩
    · exact ⟨some ⟨j,hj⟩,mem_univ _,he,hr⟩

namespace Setup
variable (b : Setup V)

lemma vacant (v : V) :
    b.remainder.degree v + ∑ j : b.BodyID, b.reserve j v ≤ 2*b.n := by
  obtain ⟨ho,hq⟩ := final_quota b.ready.history
  have hh := Coarse.portion_degree ho hq (b.G \ (b.L₀ ⊔ b.M₀)) v
  have he := (parts_apart b.prepared.bundle b.R).degree v
  rw [parts_join b.prepared.bundle, Fintype.sum_option] at he
  exact he.ge.trans hh

end Setup

namespace Position
variable {b : Setup V} (s : Position b b.ks.length)

def remaining := b.remainder ⊔ joined s.D univ

lemma fit (v : V) : s.remaining.degree v ≤ 2*b.n := by
  have he : s.remaining.degree v ≤ b.remainder.degree v + (joined s.D univ).degree v := by
    convert degree_sup b.remainder (joined s.D univ) v using 1
    unfold remaining
    congr 1
    exact Subsingleton.elim _ _
  refine he.trans ((Nat.add_le_add_left ((degree_sum s.D v).trans ?_) _).trans (b.vacant v))
  exact sum_le_sum (fun j _ => ((s.state j).done v).le)

lemma partition (e : Sym2 V) :
    count b.G e = count (s.L ⊔ s.M) e + count s.remaining e +
      ∑ i, ∑ j, count (s.F i j) e := by
  have hp : pending b.ks b.ks.length = ∅ := by
    ext i
    simp [pending,i.isLt]
  have hu : prior b.ks b.ks.length = univ := by ext i; simp [prior]
  have he := s.ledger.cover e
  rw [hp,sum_empty,processed,hu] at he
  have hh := count_le b.G e
  have hl : ∑ j, count (s.D j) e ≤ 1 := by omega
  have hs : count b.remainder e + count (joined s.D univ) e ≤ 1 := by
    rw [joined_exact hl]
    omega
  rw [remaining,count_sup hs,joined_exact hl]
  omega

lemma subset : s.remaining ≤ b.G := by
  intro u v he
  have hh := s.partition s(u,v)
  rw [count_eq.mpr (show s(u,v) ∈ s.remaining.edgeSet from he)] at hh
  have := count_le b.G s(u,v)
  exact (count_eq (J := b.G) (e := s(u,v))).mp (by omega)

lemma unused (u v : V) (he : s.remaining.Adj u v) : ¬(s.L ⊔ s.M).Adj u v := by
  intro hh
  have hu := s.partition s(u,v)
  rw [count_eq.mpr (show s(u,v) ∈ s.remaining.edgeSet from he),
    count_eq.mpr (show s(u,v) ∈ (s.L ⊔ s.M).edgeSet from hh)] at hu
  have := count_le b.G s(u,v)
  omega

lemma degree (i : b.Time) (c : b.Ink i) (v : V) : (s.F i c).degree v ≤ 2 :=
  s.ledger.degree i (by simp [prior]) c v

end Position
end LinearArboricity.Payment
