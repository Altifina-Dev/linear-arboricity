import LinearArboricity.CutTransferExitLoss
import LinearArboricity.SmallSets

/-!
Connectivity for reserving exits uses short paths of the earlier
real-edge graph. Only the containment of all short connections of the
final color is used. It suffices to retain one connected part of
a small family.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.Outlet
open Payment Payment.Ends Cycles.StageRanks Directions Scale

universe u

variable {V I : Type u} [Fintype V] [Fintype I] {d k : ℕ} {F : Fin k → SimpleGraph V}
    {R : I → Fin k → V → Finset (Tip F)} {t : I → Fin k → V → ℕ} {j : Fin k}
    {A : Finset I} {v u : V} {x y : Tip F} {l : I}

open Fragments

def Covers (N : I → Finset I) (F : Fin k → SimpleGraph V)
    (t : I → Fin k → V → ℕ) (j : Fin k) (d : ℕ) :=
  ∀ i l v u, 0 < t i j v → 0 < t l j u → ∀ p : (F j).Walk v u, p.length ≤ window d → l ∈ N i

variable {N : I → Finset I} {B : Finset I}

omit [Fintype I] in
lemma Covers.enlarge (h : Covers N F t j d) (hn : ∀ i ∈ A, ∀ l ∈ B, l ∉ N i)
    (hd : Disjoint A B) : starts F t j A d ⊆ starts F t j (A ∪ B) d := by
  intro v hv
  obtain ⟨ht,hr⟩ := (mem_filter.mp hv).2
  obtain ⟨i,hi,hv⟩ : ∃ i ∈ A, 0 < t i j v := by
    by_contra! hh
    have hh' : (∑ i ∈ A, t i j v) = 0 := sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero (hh i hi)
    omega
  have zero {u} (p : (F j).Walk v u) (hp : p.length ≤ window d) :
      ∑ l ∈ B, t l j u = 0 := by
    refine sum_eq_zero fun l hl ↦ Nat.eq_zero_of_not_pos fun hu ↦ ?_
    exact hn i hi l hl (h i l v u hv hu p hp)
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · rw [sum_union hd,ht,zero .nil (by simp),add_zero]
  · rintro u hu ⟨a,ha,h₁,p,hp,hl⟩
    refine hr u hu ⟨a,?_,h₁,p,hp,hl⟩
    have hh := (mem_filter.mp ha).2
    rw [sum_union hd,zero _ hl,add_zero] at hh
    exact mem_filter.mpr ⟨mem_univ _,hh⟩

omit [Fintype I] in
lemma Covers.extend (h : Covers N F t j d)
    (hc : ∀ B ⊆ A, B.Nonempty → Linked N B →
      (d:ℝ)/L2 d^227 ≤ (starts F t j B d).card)
    (ha : A.Nonempty) : (d:ℝ)/L2 d^227 ≤ (starts F t j A d).card := by
  let Q (B : Finset I) := B.Nonempty → (d:ℝ)/L2 d^227 ≤ (starts F t j B d).card
  have he : Q A := by
    apply all_linked (R := N) Q (by simp [Q])
    · intro B D hd hi hb he hn
      rcases B.eq_empty_or_nonempty with rfl|hb'
      · rw [empty_union] at hn ⊢
        exact he hn
      · exact (hb hb').trans (Nat.cast_le.mpr (card_le_card (h.enlarge hi hd)))
    · intro B hs hn hl _
      exact hc B hs hn hl
  exact he ha

end LinearArboricity.Terminal.Outlet

namespace LinearArboricity.Payment
open Cycles.StageRanks Terminal.Outlet Fragments Scale

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {c : ColorsAt b i s A}

noncomputable def ColorsAt.amountOf (c : ColorsAt b i s A) (j : b.BodyID) :=
  (c.T j).tag

lemma ColorsAt.exit_ready (ht : b.θ ≤ 1) (N : b.Ink i → b.BodyID → Finset b.BodyID)
    (h : ∀ k, Covers (N k) c.F c.amountOf k b.d)
    (hh : ∀ k (B : Finset b.BodyID), B.Nonempty → small b B → Linked (N k) B →
      (b.d:ℝ)/L2 b.d^227 ≤ (starts c.F c.amountOf k B b.d).card) : ExitReady c := by
  intro R hr hp hs k U hu ha hc
  have m : Marking c.F R c.amountOf := ⟨hr,hp,hs⟩
  exact m.many b.large ((h k).extend
    (fun B hb hn hl ↦ hh k B hn (ha.sub hb) hl) hu) (ha.size ht) hc

end LinearArboricity.Payment
