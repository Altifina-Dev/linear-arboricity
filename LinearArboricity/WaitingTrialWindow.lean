import LinearArboricity.WaitingTrialDecision

/-! Two terminal transfers together block at most eight vertices
in each ball of radius 2000, preserving a tenth of each window. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Sequence

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {Y Z : Finset V}
    {l : ℕ} {S : Finset (Sym2 V)}

omit [Fintype V] in
lemma survives_union (S : Finset (Sym2 V)) (Y Z : Finset V) :
    survives (survives S Y) Z = survives S (Y ∪ Z) := by
  ext e
  simp only [mem_survives,mem_union,not_or]
  constructor
  · exact fun h => ⟨h.1.1,fun v hv => ⟨h.1.2 v hv,h.2 v hv⟩⟩
  · exact fun h => ⟨⟨h.1,fun v hv => (h.2 v hv).1⟩,fun v hv => (h.2 v hv).2⟩

lemma both_recent (h : Separation.Recent G Y 1) (h' : Separation.Recent G Z 1) :
    Separation.Recent G (Y ∪ Z) 2 := by
  intro v
  rw [inter_union_distrib_left]
  exact (card_union_le _ _).trans (Nat.add_le_add (h _) (h' _))

lemma Windows.two (h : Windows H S l 5) (hs : H ≤ G) (hl : 1000 ≤ l)
    (hb : Separation.Recent G Y 2) : Windows H (survives S Y) l 10 := by
  have ha (u v) (_h : H.Adj u v) (he : s(u,v) ∈ S) (hu : u ∉ Y) (hv : v ∉ Y) :
      s(u,v) ∈ survives S Y := by
    refine mem_survives.mpr ⟨he,?_⟩
    intro w hw
    rcases Sym2.mem_iff.mp hw with rfl|rfl
    · exact hu
    · exact hv
  have hh (n : ℕ) : ∀ {x y : V} (p : H.Walk x y), p.IsPath → 1000 ≤ p.length → p.length ≤ n →
      10*Separation.count S p ≤ 10*Separation.count (survives S Y) p + p.length := by
    have hu {x y : V} (q : H.Walk x y) (hq : q.IsPath) (hl : 1000 ≤ q.length)
        (hn : q.length ≤ 2000) :
        10*Separation.count S q ≤ 10*Separation.count (survives S Y) q + q.length := by
      have := Separation.loss ha q
      have := hb.short hs q hq hn
      omega
    induction n with
    | zero => intro x y q _ hq hn; omega
    | succ n ih =>
      intro x y q hq hq' hn
      by_cases hm : q.length ≤ 2000
      · exact hu q hq hq' hm
      obtain ⟨z,a,b,he,rfl⟩ := Separation.segment q hq'
      have h' := hu a hq.of_append_left he.ge (by omega)
      rw [Walk.length_append] at hn hm ⊢
      have hb := ih b hq.of_append_right (by omega) (by omega)
      rw [Separation.count_append,Separation.count_append]
      omega
  intro x y p hp he
  have hu := hh _ p hp (by omega) le_rfl
  have ht := h p hp he
  unfold Separation.count at hu
  omega

end LinearArboricity.Terminal.Sequence
