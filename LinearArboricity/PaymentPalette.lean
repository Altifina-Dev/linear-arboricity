import LinearArboricity.PaymentFinal
import LinearArboricity.Construction

/-! Reindex the receiver, remainder and full batches by the
prescribed number of colors. The edge count identities imply the
actual disjoint decomposition and locate each remainder color. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment

open Body Scale Waiting Splitting Cycles Cycles.StageRanks Terminal.Sequence

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {n q : ℕ}
    {X Z : Finset V} {H G : SimpleGraph V} {C L : Fin n → SimpleGraph V}
    {k : Fin n → Kind} {t : Fin n → b.Time}
    {B : b.Time → Edges V} {T : b.Time → Tickets V}
    {F : Fin q → SimpleGraph V} {r : Fin q}

omit [Fintype V] in
lemma exactly {I : Type*} [Fintype I] (F : I → SimpleGraph V)
    (h : ∀ e, count G e = ∑ j, count (F j) e) :
    (∀ i, F i ≤ G) ∧ (∀ x y, G.Adj x y → ∃! i, (F i).Adj x y) := by
  constructor
  · intro j x y he
    have hh := count_here F j s(x,y)
    rw [← h,count_eq.mpr (show s(x,y) ∈ (F j).edgeSet from he)] at hh
    exact count_eq.mp (le_antisymm (count_le G _) hh)
  · intro x y he
    have hh := h s(x,y)
    rw [count_eq.mpr (show s(x,y) ∈ G.edgeSet from he)] at hh
    have hc : (univ.filter (fun i => (F i).Adj x y)).card = 1 := by
      rw [card_filter]
      simpa only [count,tick,mem_edgeSet] using hh.symm
    obtain ⟨i,hi⟩ := card_eq_one.mp hc
    exact ⟨i,(mem_filter.mp (hi.symm ▸ mem_singleton_self i :
      i ∈ univ.filter (fun j => (F j).Adj x y))).2,fun j hj => mem_singleton.mp
      (hi ▸ (mem_filter.mpr ⟨mem_univ _,hj⟩ : j ∈ univ.filter (fun j => (F j).Adj x y)))⟩

namespace Prime

variable {P : Result b} {f : Run b P (guards b)} {K : ℝ}

lemma remainder_sub (p : Pass f K) (j : Fin b.n) : p.F j ≤ f.last.remaining := by
  intro u v he
  have hh := count_here p.F j s(u,v)
  rw [count_eq.mpr (show s(u,v) ∈ (p.F j).edgeSet from he)] at hh
  have hp := p.account s(u,v)
  have hc := count_sub p.mono s(u,v)
  have hu := count_le f.last.remaining s(u,v)
  exact (count_eq (J := f.last.remaining) (e := s(u,v))).mp (by omega)

abbrev Slots (b : Setup V) := Option (Fin b.n ⊕ Σ i : b.Time, b.Ink i)

noncomputable def index (b : Setup V) : Slots b ≃ Fin (b.q+1) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_option,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,
      Fintype.card_fin]
    simp only [Setup.Ink,Fintype.card_fin]
    have hh := cost_sum b.schedule
    rw [Fintype.sum_option] at hh
    exact congrArg (· + 1) hh)

def graph (p : Pass f K) : Slots b → SimpleGraph V
  | none => p.B ⊔ p.U
  | some (.inl j) => p.F j
  | some (.inr ⟨i,j⟩) => f.last.F i j

noncomputable def palette (p : Pass f K) := graph p ∘ (index b).symm

lemma color_count (p : Pass f K) (e : Sym2 V) :
    count b.G e = ∑ j, count (palette p j) e := by
  rw [← Equiv.sum_comp (index b) (fun j => count (palette p j) e),
    Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_sigma]
  simp only [palette,Function.comp_apply,Equiv.symm_apply_apply,graph]
  rw [f.last.partition,p.account,add_assoc]

lemma receiver_eq (p : Pass f K) : palette p (index b none) = p.B ⊔ p.U := by
  simp [palette,graph]

lemma coloring (p : Pass f K) : Coloring b.G (palette p) (index b none) := by
  obtain ⟨sub,unique⟩ := exactly (palette p) (color_count p)
  refine ⟨sub,unique,?_,?_⟩
  · rw [receiver_eq]
    exact p.receiver.linear
  · intro j hn v
    obtain ⟨y,rfl⟩ := (index b).surjective j
    rw [show palette p (index b y) = graph p y by simp [palette]]
    rcases y with _ | (l|⟨i,l⟩)
    · exact (hn rfl).elim
    · exact (p.quality l).1 v
    · exact f.last.degree i l v

end Prime
end LinearArboricity.Payment
